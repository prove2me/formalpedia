-- Prove2me | Theorems.hex_a1.hex_79.Thm_Formalism_FourierDecayAlt_P_SmoothExtensionClosedSet_local_smooth
-- name    : Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet.local_smooth
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T17:00:47.777363+00:00
-- url     : https://prove2.me/theorems/a1794656-cad7-5f32-86f5-f229b2f08cee
-- title:
--   Smooth Extension Closed Set: local smooth
-- statement:
--   The Smooth Extension Closed Set construction uses the local smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AutomorphicInSphericalLevel.lean#L216-L330
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AutomorphicInSphericalLevel.lean#L216-L330

import Definitions.hex_71.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FlagStabilizerFixesFrame
import Definitions.hex_7e.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsSmoothExt
import Definitions.hex_92.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundX
import Definitions.hex_3d.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AutomorphicInSphericalLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Set Filter Topology Metric PI.PolynomialProperness
noncomputable section
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet.local_smooth (Bs : B.RealPlaceData k r Wp Wq) (ν' : Fin (2 * r + k + 1) → ℂ) (m₀ : B.Mat k r)
    (μ0 μ0' : Measure (Mt k r)) (hμ0 : B.IsHaarOn (C2.N0set k r Bs.z) μ0)
    (hμ0' : B.IsHaarOn (C2.N0set k r Bs.z') μ0') (sec : G.Mat (r + 1) → Mt k r) (hsec : PBI.IsSec Bs ν' m₀ sec)
    (F : B.Mat k r → (Wq →L[ℂ] Wp)) (R : ℝ) (hR : ∀ g ∈ B.GV k r, F g ≠ 0 → B.gN g ≤ R)
    (Ft : Mt k r → (Wq →L[ℂ] Wp)) (hFt : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ft)
    (hFtF : ∀ x : Mt k r, Matrix.of x ∈ B.GV k r → Ft x = F (Matrix.of x)) (Z₀ : G.Mat (r + 1))
    (hZ₀ : 0 < PBI.gPoly (Tz k r Bs.z * Tz k r Bs.z') (Matrix.of Z₀)) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (PBI.phi0 Bs μ0 μ0' sec F) Z₀ := by sorry
