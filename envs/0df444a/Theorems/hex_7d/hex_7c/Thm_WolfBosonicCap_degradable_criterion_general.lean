-- Prove2me | Theorems.hex_7d.hex_7c.Thm_WolfBosonicCap_degradable_criterion_general
-- name    : WolfBosonicCap.degradable_criterion_general
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:31.156505+00:00
-- url     : https://prove2.me/theorems/7d7cb96f-4a2c-5859-b16e-c9f1ac669cda
-- title:
--   Footnote [18] — degradability criterion (14) when $N_E\neq N_S$; (15) necessary for $N_E>N_S$
-- statement:
--   Let $T$ be the Gaussian channel of a symplectic dilation $S=\begin{pmatrix}A&B\\C&D\end{pmatrix}$ with a minimally represented environment of $N_E\le 2N_S$ modes in the vacuum and a system of $N_S$ modes (so $X=D$ and $Y=CC^T$; standing assumption of the section, p. 4). Assume the diagonal blocks $A$ and $D$ are non-singular. Then:
--
--   1. $T$ is degradable if and only if (14) holds:
--   $$(\mathbb 1+i\sigma)-K(\mathbb 1+i\sigma)K^T\ge0,\qquad K=C^TD^{-T}\sigma D^{-1}C ;$$
--   2. if $N_E>N_S$ and $T$ is degradable, then (15) holds: $(2X\sigma X^T\sigma^T-\mathbb 1)Y\ge0$.
--
--   Differences from the source:
--   - encoding: N bosonic modes with canonical operators R, density operators and channels on L²(ℝ^N) → Fock-basis arrays on ℓ²(M → ℕ) for a finite mode type M; trace class, density operators and channels (CPTP on trace class, all finite amplifications) from the published Dependency50.P33; W_ξ = e^{iξ·R} as the product of the published Fock displacement matrices (Dependency50.P39); reason: unitarily equivalent model (Hermite functions); no cutoff; the same instances
--   - encoding: T degradable: ∃ channel T′ with T′ ∘ T = T_c, T_c the conjugate channel of the (Gaussian) dilation → ∃ a complement T_c of T from some isometry (published Frontier18.P01.Complementary) and a channel T′ with T′ ∘ T = T_c on all states; reason: complements of a channel are related by partial isometries of their environments (Stinespring uniqueness), so degradability does not depend on the dilation
--   - encoding: p. 4 convention T: γ ↦ XγXᵀ + Y with X = D, Y = CγECᵀ, γE = 𝟙, S = (A B; C D) symplectic → T is IsGaussianChannel Dᵀ (C Cᵀ) T in the convention of Eq. (2) (χ_{T(ρ)}(ξ) = χ_ρ(Dᵀξ)e^{−ξ·CCᵀξ/4}), S = fromBlocks A B C D with SσSᵀ = σ_E ⊕ σ_S; reason: X_{p.4} = X_{Eq.(2)}ᵀ; the vacuum environment gives Y = CCᵀ; the channel of the dilation is the unique map with this action
--   - reading: '≥ 0' for the real, generally non-symmetric matrix (2XσXᵀσᵀ − 𝟙)Y → Matrix.PosSemidef (symmetric and xᵀMx ≥ 0); reason: positive semidefiniteness of a matrix presupposes Hermiticity; for real matrices this is symmetry (planning reading)
--   - reading: '(14) is still a necessary and sufficient condition' for N_E > N_S, footnote [18]: 'the only assumption ... is non-singularity of A and D' → (14) ⟺ degradable for every N_E, N_S with A, D non-singular; reason: footnote [18] gives exactly this generality; it specializes to N_E > N_S; for N_E < N_S the paper says to follow the same lines; 'merely necessary' for (15) is stated as the implication, the paper gives no counterexample to sufficiency
-- source:
--   M. M. Wolf, D. Pérez-García, G. Giedke, Quantum Capacities of Bosonic Channels, arXiv:quant-ph/0606132v1, p. 4 and footnote [18], p. 5

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_17.hex_43.Def_QAlgorithms_Papers_Independent_Frontier18_P01
import Definitions.hex_43.hex_5e.Def_WolfBosonicCap_PhaseSpace
import Definitions.hex_e0.hex_d7.Def_WolfBosonicCap_Moments
import Definitions.hex_d3.hex_a1.Def_WolfBosonicCap_Composite
import Definitions.hex_73.hex_19.Def_WolfBosonicCap_GaussianChannel
import Definitions.hex_75.hex_71.Def_WolfBosonicCap_Capacity
import Definitions.hex_7a.hex_4f.Def_WolfBosonicCap_Degradable
import Definitions.hex_bc.hex_93.Def_WolfBosonicCap_OneWayDistillation
import Definitions.hex_fc.hex_57.Def_WolfBosonicCap_Teleportation

open Matrix
open scoped ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClass IsTraceClassChannel)

attribute [local instance] Classical.propDecidable

namespace WolfBosonicCap

/-- Footnote [18] (arXiv:quant-ph/0606132v1, p. 4): for a Gaussian channel with a symplectic dilation
`S = (A B; C D)` (minimally represented environment of `N_E ≤ 2N_S` modes in the vacuum, system of
`N_S` modes) whose diagonal
blocks `A`, `D` are non-singular, condition (14) is necessary and sufficient for degradability; if
`N_E > N_S`, condition (15) is necessary. -/
theorem degradable_criterion_general {E S : Type} [Fintype E] [Fintype S]
    (hmin : Fintype.card E ≤ 2 * Fintype.card S)
    (A : Matrix (Phase E) (Phase E) ℝ) (B : Matrix (Phase E) (Phase S) ℝ)
    (C : Matrix (Phase S) (Phase E) ℝ) (D : Matrix (Phase S) (Phase S) ℝ)
    (hS : IsSymplecticDilation A B C D) (hA : IsUnit A.det) (hD : IsUnit D.det)
    (T : Op S → Op S) (hT : IsGaussianChannel Dᵀ (C * Cᵀ) T) :
    (IsDegradable T ↔ (mat14 C D).PosSemidef) ∧
    (Fintype.card S < Fintype.card E → IsDegradable T → (mat15 C D).PosSemidef) := by sorry

end WolfBosonicCap
