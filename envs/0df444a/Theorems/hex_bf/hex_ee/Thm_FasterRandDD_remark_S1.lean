-- Prove2me | Theorems.hex_bf.hex_ee.Thm_FasterRandDD_remark_S1
-- name    : FasterRandDD.remark_S1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:18:54.399654+00:00
-- url     : https://prove2.me/theorems/bfee12f7-26cf-5be2-849f-1f2919638f60
-- title:
--   Remark S1 (corrected: every g ∈ G commutes with H₀) — Theorem S5 with unequal pulse intervals
-- statement:
--   In the setting of Theorem S5 (finite-dimensional system and bath; Hermitian $H_0$, $H_{SB}$; $J=\|H_{SB}\|$, $\beta=\|H_0\|$; a finite group $G$ of system unitaries each commuting with $H_0$; frames $g_0,\dots,g_{L-1}\in G$, $L\ge1$), let the intervals $\tau_0,\dots,\tau_{L-1}\ge0$ be arbitrary, $T=\sum_\ell\tau_\ell$, $D=\prod_\ell g_\ell e^{-i(H_0+H_{SB})\tau_\ell}g_\ell^\dagger$, and assume the weighted decoupling condition $\sum_\ell\tau_\ell\,g_\ell H_{SB}g_\ell^\dagger=0$. Then the sequence-randomized channel $\mathcal R(\rho)=|G|^{-1}\sum_{g\in G}(gDg^\dagger)\rho(gDg^\dagger)^\dagger$ satisfies
--   $$\|\mathcal R-\mathcal U_0\|_\diamond\le\|D-U_0\|^2+J^2T^2\Big[1+\frac T2(2\beta+J)\Big],\qquad \mathcal U_0(\rho)=U_0\rho U_0^\dagger,\ U_0=e^{-iH_0T}.$$
--
--   Differences from the source:
--   - correction: [g_ℓ, H₀] = 0 for the sequence elements g_ℓ only → [g ⊗ I, H₀] = 0 for every g ∈ G; reason: the proof uses it for every g ∈ G ('by assumption g ∈ G commutes with H₀', PDF p. 20) and p. 2 says G is chosen to commute with the system Hamiltonian; without it the bound is false: one qubit, trivial bath, H₀ = X, H_SB = 0, G = {I, Z}, L = 1, g₀ = I, τ = π/4 gives D = U₀ and right side 0, but R(|0⟩⟨0|) = I/2 while 𝒰₀(|0⟩⟨0|) is pure (ZU₀Z|0⟩ ⊥ U₀|0⟩), so ‖R − 𝒰₀‖_⋄ ≥ 1; excluded cases: groups with an element not commuting with H₀
--   - reading: 'the results can be extended … Following the proof of Theorem S5' (the claim is the bound (S122)) → the bound (S122) with T = Σ_ℓ τ_ℓ; reason: the remark asserts Theorem S5's conclusion for unequal intervals
--   - encoding: a finite decoupling group G of system unitaries → a nonempty finite set of unitary matrices closed under products; reason: a nonempty finite subset of the unitary group closed under multiplication is a subgroup, and every finite group of unitaries is such a set
--   - encoding: D = ∏_{ℓ=0}^{L−1} g_ℓ e^{−i(H₀+H_SB)τ} g_ℓ† (order of the product not specified) → D = F_{L−1}⋯F₀ (interval ℓ = 0 acts first); reason: this is the order of the toggling frame V(t) = g_ℓ H_SB g_ℓ† on [ℓτ,(ℓ+1)τ) used in (S124)-(S125), (S57), (S68)
--   - reading: an arbitrary bath (dimension not stated) and channels in the diamond/trace norm framework of Watrous [46] → finite-dimensional system and bath of arbitrary dimensions (finite index types); reason: the paper's channel framework (diamond and trace norms, partial trace) is finite-dimensional; planning decision recorded in BRIEF standing assumptions
--   - encoding: ‖·‖_⋄ (unhalved, (S162)) → the published unhalved diamond norm RandomDimReduction.Channel.diamond (reference of the input's dimension), valued in ℝ≥0∞, compared with ENNReal.ofReal of the real bound; reason: same norm; the bound is nonnegative so the ℝ≥0∞ comparison is the real one
--   - generalization: H₀ = H_S⊗I_B + I_S⊗H_B (p. 2, Eq. (6)) → any Hermitian H₀ on H_S⊗H_B commuting with every g⊗I_B, g ∈ G; reason: the statement and its proof use only Hermiticity, β = ‖H₀‖ and the commutation of G with H₀; every H_S⊗I_B + I_S⊗H_B is such an H₀, so the item specializes to the printed claim
-- source:
--   C. Yi, L. Kim, M. Marvian, Faster Randomized Dynamical Decoupling, arXiv:2409.18369v2, Remark S1, SM p. 14 (PDF p. 21)

import Mathlib
import Definitions.hex_d2.hex_f3.Def_RandomDimReduction_Channel_Diamond
import Definitions.hex_a8.hex_de.Def_FasterRandDD_Evolution
import Definitions.hex_af.hex_4f.Def_FasterRandDD_DD

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

/-!
Remark S1 (Theorem S5 with unequal pulse intervals) — Yi, Kim, Marvian, *Faster Randomized
Dynamical Decoupling*, arXiv:2409.18369v2, SM p. 14 (PDF p. 21).

Setting of Theorem S5 with intervals `τ₀, …, τ_{L-1} ≥ 0`, `T = Σ_ℓ τ_ℓ`,
`D = Π_ℓ g_ℓ e^{-i(H₀ + H_SB)τ_ℓ} g_ℓ†` (interval `ℓ = 0` first) and the weighted decoupling
condition `Σ_ℓ τ_ℓ g_ℓ H_SB g_ℓ† = 0`; the conclusion is the bound (S122).
-/

namespace FasterRandDD

theorem remark_S1 {s b : Type} [Fintype s] [DecidableEq s] [Fintype b] [DecidableEq b]
    (H0 HSB : Matrix (s × b) (s × b) ℂ) (hH0 : H0.IsHermitian) (hHSB : HSB.IsHermitian)
    (G : Finset (Matrix s s ℂ)) (hGne : G.Nonempty)
    (hGu : ∀ g ∈ G, g ∈ Matrix.unitaryGroup s ℂ)
    (hGmul : ∀ g ∈ G, ∀ h ∈ G, g * h ∈ G)
    (hGcomm : ∀ g ∈ G, Commute (liftSys b g) H0)
    (L : ℕ) (hL : 1 ≤ L) (gs : Fin L → Matrix s s ℂ) (hgs : ∀ ℓ, gs ℓ ∈ G)
    (τ : Fin L → ℝ) (hτ : ∀ ℓ, 0 ≤ τ ℓ)
    (hdec : ∑ ℓ, (τ ℓ : ℂ) • (liftSys b (gs ℓ) * HSB * (liftSys b (gs ℓ))ᴴ) = 0) :
    let T : ℝ := ∑ ℓ, τ ℓ
    let J := ‖HSB‖
    let β := ‖H0‖
    let D := ddPropagator H0 HSB gs τ
    let U0 := freeEvol H0 T
    RandomDimReduction.Channel.diamond
        (fun ρ => randChannel (fun g : G => (g : Matrix s s ℂ)) D ρ - conjChannel U0 ρ) ≤
      ENNReal.ofReal (‖D - U0‖ ^ 2 + J ^ 2 * T ^ 2 * (1 + T / 2 * (2 * β + J))) := by sorry
