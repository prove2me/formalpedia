-- Prove2me | Theorems.hex_8f.hex_e3.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_ffl_opApply
-- name    : Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms.ffl_opApply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T06:41:42.059622+00:00
-- url     : https://prove2.me/theorems/8fe3a6c7-a914-48d1-835a-fc1d2c1f4b0d
-- title:
--   Limit Normal Forms: ffl op Apply
-- statement:
--   The Limit Normal Forms construction uses the ffl op Apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/OpLocal.lean#L189-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/OpLocal.lean#L189-L258

import Definitions.hex_45.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatOpA
import Definitions.hex_45.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeCut
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_41.hex_90.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UsCompose
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_3e.hex_09.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_OpLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set
open scoped ContDiff Topology
set_option linter.unusedSectionVars false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms.ffl_opApply (D : RealPlaceData k r Wp Wq) {O UU : Set (Mat k r)} (hO : Q.IsDom k r D.z D.z' 0 O)
    (hOU : ∀ g ∈ O, g ∈ GV k r → g ∈ UU) {Θ : DiffOp k r Wp Wq} (hS : ∀ T ∈ Θ, CkOn ⊤ UU T.coef)
    (hC : Commutes D UU Θ) {J : Mat k r → (Wq →L[ℂ] Wp)} (hJ : J ∈ Q.FFl k r D.z D.z' D.π D.π' 0 O) :
    opApply Θ J ∈ Q.FFl k r D.z D.z' D.π D.π' 0 O := by sorry
