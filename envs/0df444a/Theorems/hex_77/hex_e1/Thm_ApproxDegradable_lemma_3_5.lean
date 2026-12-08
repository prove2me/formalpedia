-- Prove2me | Theorems.hex_77.hex_e1.Thm_ApproxDegradable_lemma_3_5
-- name    : ApproxDegradable.lemma_3_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:35:13.335474+00:00
-- url     : https://prove2.me/theorems/77e18555-018a-548e-ab5a-647349ea8d5e
-- title:
--   Lemma 3.5: $I(\dots:B_j:\dots)_\sigma-I(\dots:E_j:\dots)_\eta\ge-\frac\varepsilon2\log(|E|-1)-h(\frac\varepsilon2)-\varepsilon\log|E|-(1+\frac\varepsilon2)h(\frac\varepsilon{2+\varepsilon})$
-- statement:
--   Let $\varepsilon\ge0$ and let $\Phi:S(A)\to S(B)$ (environment $E$) and $\Xi:S(B)\to S(E)$ be channels with $\|\Phi^c-\Xi\circ\Phi\|_\diamond\le\varepsilon$, $\varepsilon\le2$. Let $j\in[n]$, let $\rho$ be a state on $A_1\dots A_n$ with $A_j=A$, and let $\sigma=\Phi_{A_j\to B_j}(\rho)$, $\eta=\Phi^c_{A_j\to E_j}(\rho)$. Then
--   $$I(A_1:\dots:A_{j-1}:B_j:A_{j+1}:\dots:A_n)_\sigma-I(A_1:\dots:A_{j-1}:E_j:A_{j+1}:\dots:A_n)_\eta\ge-\frac\varepsilon2\log(|E|-1)-h\Big(\frac\varepsilon2\Big)-\varepsilon\log|E|-\Big(1+\frac\varepsilon2\Big)h\Big(\frac\varepsilon{2+\varepsilon}\Big).$$
--   Logarithms base 2; $I$ is the multivariate mutual information of p. 7. ($\nu=\Xi(\sigma)$ is notation of the proof only.)
--
--   Differences from the source:
--   - encoding: a channel Φ : S(A) → S(B) with a Stinespring isometry V : A → B ⊗ E, complementary channel Φc(ρ) = tr_B VρV†, |E| = dim E → a Kraus family N : QChannel a b (environment E indexed by N.ι, |E| = card N.ι), Φc = complChannel N (Kraus operators (L_j)_{k,x} = (K_k)_{j,x}); reason: a Kraus family {K_k} is the same datum as the isometry V = Σ_k K_k ⊗ |k⟩_E, and every isometry V : A → B ⊗ E arises this way (K_k = (1 ⊗ ⟨k|)V)
--   - encoding: ‖Θ‖⋄ = max_{ρ ∈ D(A⊗A)} ‖(Θ ⊗ I_A)(ρ)‖tr (unhalved) → WildeQIT.diamondNorm, the supremum over all reference dimensions n and density operators on R_n ⊗ A of the trace norm (unhalved); reason: for a difference of channels a reference of dimension |A| attains the supremum, so the two values coincide; both are unhalved
--   - encoding: log base 2; H(ρ) = −tr ρ log ρ; h(α) = −α log α − (1−α) log(1−α) on [0, 1] → ZeroCapacityChannels.vnEntropy (bits, continuous functional calculus) and ApproxDegradable.binEnt (the same formula with Real.logb 2); reason: the same functions on density operators and on [0, 1]; every argument of binEnt lies in [0, 1]
--   - encoding: ε with h(ε/2) occurring, h defined on [0, 1] (ε ≥ 0 implicit) → hypothesis ε ≤ 2; ε ≥ 0 follows from the diamond-norm hypothesis since the diamond norm is nonnegative; reason: h(ε/2) is defined only for ε ≤ 2, and every channel is ε-degradable for some ε ∈ [0, 2] (p. 5; channel distances are ≤ 2), so every printed instance is kept
--   - generalization: log(|E| − 1), undefined for |E| = 1 → Real.logb 2 (|E| − 1), which is 0 at |E| = 1; reason: the Lean statement also covers |E| = 1 (where Φc is trivial) and specializes to the printed statement for every |E| ≥ 2
--   - encoding: a state ρ_{A1…An} with the channel acting on system A_j → a density matrix ρ on A_j ⊗ (⊗_{i ≠ j} A_i), index type a × Π_{i : {i : Fin n // i ≠ j}} β i, the channel acting on the first factor (applyFirst); reason: reordering tensor factors is a unitary relabelling, and the multivariate mutual information is symmetric in its systems; n ≥ 1 because j ∈ [n]
-- source:
--   D. Sutter, V. B. Scholz, A. Winter, R. Renner, Approximate Degradable Quantum Channels, arXiv:1412.0980v3, Lemma 3.5, p. 7 (PDF 7)

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_93.hex_a5.Def_WildeQIT_diamondNorm
import Definitions.hex_06.hex_80.Def_ZeroCapacityChannels_Basics
import Definitions.hex_23.hex_a8.Def_ZeroCapacityChannels_coherentInfo
import Definitions.hex_2f.hex_e5.Def_ZeroCapacityChannels_privateInfo
import Definitions.hex_37.hex_64.Def_ApproxDegradable_binEnt
import Definitions.hex_fd.hex_e2.Def_ApproxDegradable_Channels
import Definitions.hex_83.hex_25.Def_ApproxDegradable_multiMI

open Matrix WildeQIT ZeroCapacityChannels

namespace ApproxDegradable

open Classical in
/-- **Lemma 3.5**, arXiv:1412.0980v3, p. 7. Let `Φ : S(A) → S(B)` (environment `E`) and
`Ξ : S(B) → S(E)` satisfy `‖Φc − Ξ ∘ Φ‖⋄ ≤ ε`, `ε ≤ 2`. Let `j ∈ [n]`, let `ρ` be a state of
`A1 … An` with `Aj = A` (written `A_j ⊗ (⊗_{i ≠ j} A_i)`), `σ := Φ_{Aj→Bj}(ρ)`,
`η := Φc_{Aj→Ej}(ρ)`. Then
`I(A1:…:Bj:…:An)_σ − I(A1:…:Ej:…:An)_η ≥ −(ε/2) log(|E|−1) − h(ε/2) − ε log|E| − (1+ε/2) h(ε/(2+ε))`.
Logarithms base 2. -/
theorem lemma_3_5 {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (N : QChannel a b) (Ξ : QChannel b N.ι) (ε : ℝ) (hε2 : ε ≤ 2)
    (hdeg : diamondNorm (complChannel N) (compChannel Ξ N) ≤ ε)
    (n : ℕ) (j : Fin n) (β : {i : Fin n // i ≠ j} → Type) [∀ i, Fintype (β i)]
    [∀ i, DecidableEq (β i)] (ρ : Matrix (a × ((i : {i : Fin n // i ≠ j}) → β i))
      (a × ((i : {i : Fin n // i ≠ j}) → β i)) ℂ) (hρ : IsDensity ρ) :
    multiMIAt (applyFirst N ρ) - multiMIAt (applyFirst (complChannel N) ρ) ≥
      -(ε / 2) * Real.logb 2 ((Fintype.card N.ι : ℝ) - 1) - binEnt (ε / 2) -
        ε * Real.logb 2 (Fintype.card N.ι : ℝ) - (1 + ε / 2) * binEnt (ε / (2 + ε)) := by sorry

end ApproxDegradable
