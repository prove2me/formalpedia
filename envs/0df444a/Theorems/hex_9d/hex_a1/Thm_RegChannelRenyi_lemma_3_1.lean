-- Prove2me | Theorems.hex_9d.hex_a1.Thm_RegChannelRenyi_lemma_3_1
-- name    : RegChannelRenyi.lemma_3_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:51:50.858484+00:00
-- url     : https://prove2.me/theorems/9da16bee-7578-50b4-ae16-0e2a403d374c
-- title:
--   Lemma 3.1: 0 ≤ C_s ≤ D_max(E‖F), monotonicity in s, pure inputs suffice, the closed forms (13) and additivity (14)
-- statement:
--   Let $E,F\in\mathrm{CPTP}(A,B)$ and $s\in[0,1)$. Then $0\le C_s(E,F)\le D_{\max}(E\|F)$ and $C_r(E,F)\le C_s(E,F)$ for $0\le r<s$. Pure input states suffice in (12): $C_s(E,F)$ equals the supremum of $q_s(T,|\psi\rangle\langle\psi|)$ over finite references $R$, $T>0$ and unit vectors $\psi$ on $R\otimes A$. Moreover, for $s>0$, $C_s(E,F)=\frac1s\sup_{R,\,T>0}D_{\max}(E^*_R(T^s)\|(F^*_RT)^s)$, and $C_0(E,F)=\sup_{R,\,T>0}\lambda_{\max}(E^*_R(\log T)-\log F^*_R(T))$ (13). Finally, for $E_i,F_i\in\mathrm{CPTP}(A_i,B_i)$, $i\in\{1,2\}$, $C_s(E_1\otimes E_2,F_1\otimes F_2)=C_s(E_1,F_1)+C_s(E_2,F_2)$ (14).
--
--   Differences from the source:
--   - encoding: A a (nonzero) Hilbert space with S(A) ≠ ∅ → [Nonempty a]; reason: excludes only dim A = 0, where S(RA) is empty and the statement is degenerate
--   - encoding: values in [−∞, +∞] → EReal (+∞ = ⊤); reason: Lean convention; same values
--   - encoding: suprema over finite reference systems R of unrestricted dimension and pure inputs |ψ⟩_RA → R = ℂ^{k+1} for k : ℕ and unit vectors ψ on Fin (k+1) × a; reason: every finite-dimensional R is isomorphic to some ℂ^{k+1}; R = 0 contributes nothing
--   - encoding: channel D_max(E‖F) → D_max(J_E‖J_F) of the unnormalized Choi matrices; reason: the paper's identity D_max(E‖F) = D_max(J_E‖J_F) (p. 3)
--   - reading: (13) first identity "C_s = (1/s) sup_{T>0} D_max(E*_R(T^s)‖(F*_R T)^s)" for s ∈ [0,1) → stated for 0 < s < 1, the supremum also over finite references R; reason: the factor 1/s is undefined at s = 0, where the second identity of (13) applies; T lives on R ⊗ B with R ranging as in (12)
--   - encoding: "pure input states suffice in Equation (12)" → C_s equals the supremum restricted to ρ = |ψ⟩⟨ψ|; reason: the restricted supremum is never larger; equality is the claim
-- source:
--   Schmitt and Sutter, arXiv:2609.29885v1, Lemma 3.1, p. 3

import Mathlib
import Definitions.hex_2c.hex_8d.Def_RegChannelRenyi_Variational

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology

noncomputable section

namespace RegChannelRenyi

/-- Lemma 3.1 (arXiv:2609.29885v1, p. 3): for `E, F ∈ CPTP(A,B)` and `s ∈ [0,1)`:
`0 ≤ C_s ≤ D_max(E‖F)`; `C_r ≤ C_s` for `0 ≤ r < s`; pure inputs suffice in (12);
the closed forms (13); and additivity (14) under tensor products. -/
theorem lemma_3_1 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Nonempty a]
    (E F : MatrixMap a b ℂ) (hE : IsCPTP E) (hF : IsCPTP F) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    -- bounds
    (0 ≤ Cvar E F s ∧ Cvar E F s ≤ channelDmax E F) ∧
    -- monotonicity in `s`
    (∀ r : ℝ, 0 ≤ r → r < s → Cvar E F r ≤ Cvar E F s) ∧
    -- pure input states suffice in (12)
    (Cvar E F s = ⨆ (k : ℕ) (T : Matrix (Fin (k + 1) × b) (Fin (k + 1) × b) ℂ) (_ : T.PosDef)
        (ψ : Fin (k + 1) × a → ℂ) (_ : IsUnitVec ψ), ((qfun E F s T (pureState ψ) : ℝ) : EReal)) ∧
    -- (13), first identity (`s > 0`)
    (0 < s → Cvar E F s = (((1 : ℝ) / s : ℝ) : EReal) *
        ⨆ (k : ℕ) (T : Matrix (Fin (k + 1) × b) (Fin (k + 1) × b) ℂ) (_ : T.PosDef),
          dmax (adjointMap (idTensor (Fin (k + 1)) E) (mpow T s))
            (mpow (adjointMap (idTensor (Fin (k + 1)) F) T) s)) ∧
    -- (13), second identity
    (Cvar E F 0 = ⨆ (k : ℕ) (T : Matrix (Fin (k + 1) × b) (Fin (k + 1) × b) ℂ) (_ : T.PosDef),
        lamMax (adjointMap (idTensor (Fin (k + 1)) E) (mlog T) -
          mlog (adjointMap (idTensor (Fin (k + 1)) F) T))) ∧
    -- (14), additivity
    (∀ {a₁ b₁ a₂ b₂ : Type} [Fintype a₁] [DecidableEq a₁] [Fintype b₁] [DecidableEq b₁]
        [Fintype a₂] [DecidableEq a₂] [Fintype b₂] [DecidableEq b₂]
        (E₁ F₁ : MatrixMap a₁ b₁ ℂ) (E₂ F₂ : MatrixMap a₂ b₂ ℂ),
        IsCPTP E₁ → IsCPTP F₁ → IsCPTP E₂ → IsCPTP F₂ →
        Cvar (MatrixMap.kron E₁ E₂) (MatrixMap.kron F₁ F₂) s = Cvar E₁ F₁ s + Cvar E₂ F₂ s) := by sorry

end RegChannelRenyi
