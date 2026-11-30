-- Prove2me | Theorems.hex_94.hex_af.Thm_GlobalTheory_PlaceInt_MatJac_det_jacobian_matV
-- name    : GlobalTheory.PlaceInt.MatJac.det_jacobian_matV
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:25:55.28583+00:00
-- url     : https://prove2.me/theorems/94af7d28-4125-4158-b5f5-11ebacdb37fb
-- title:
--   Mat Jac: det jacobian mat V
-- statement:
--   The Mat Jac construction uses the det jacobian mat V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/DetJacobianFormalModuleMatrixEqConstMulUnit.lean#L334-L341
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/DetJacobianFormalModuleMatrixEqConstMulUnit.lean#L334-L341

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupLawCompMulNZero
import Definitions.hex_4c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GermPointsNoConstantTermFirstZero
import Definitions.hex_70.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_DetJacobianFormalModuleMatrixEqConstMulUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB IsLocalRing
open GlobalTheory GlobalTheory.PlaceInt GlobalTheory.PlaceInt.MatJac
open GlobalTheory.GaugeAdjoint

theorem GlobalTheory.PlaceInt.MatJac.det_jacobian_matV : ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [IsAdicComplete (maximalIdeal V) V] [CharZero V] (d : ℕ) (O : Type) [CommRing O] [StarRing O]
    (B : FB V d O) (n : ℕ) (p : Matrix (Fin n) (Fin n) O), ∃ U : (PS V n d)ˣ,
    Matrix.det (Matrix.of fun i j : Fin n × Fin d =>
      MvPowerSeries.pderiv V j (matV B p (fun j => pt V (n := n) d j) i.1 i.2)) =
      MvPowerSeries.C (jacM B p) * (U : PS V n d) := by sorry
