-- Prove2me | Theorems.hex_9b.hex_62.Thm_GlobalTheory_CovDomGrp_mul_eOf_Pc_apply
-- name    : GlobalTheory.CovDomGrp.mul_eOf_Pc_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:42:12.520497+00:00
-- url     : https://prove2.me/theorems/9b62fa28-a326-5047-987b-a89dc4776050
-- title:
--   Cov Dom Grp: mul e Of Pc apply
-- statement:
--   The Cov Dom Grp construction uses the mul e Of Pc apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicFrameUnitriangularIffFlagPreserved.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicFrameUnitriangularIffFlagPreserved.lean#L16-L20

import Mathlib
import Definitions.hex_d7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoordEquivSymmApply
import Definitions.hex_21.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFrameUnitriangularIffFlagPreserved
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.PoincareInHH.PoincareSetting GlobalTheory.CovDom GlobalTheory.CovDomGrp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CovDomGrp
variable {D : D7} (X : HidaSetting D)

theorem GlobalTheory.CovDomGrp.mul_eOf_Pc_apply (u : D.what₂.Word)
    (γ : Matrix (Fin (2 * D.R.rS + D.R.k + 1)) (Fin (2 * D.R.rS + D.R.k + 1)) D.host.E)
    (i : Fin (2 * D.R.rS + D.R.k + 1)) (a : Fin D.R.rS) :
    (γ * GlobalTheory.SgAlg.eOf (Pc X u)) i a = (γ *ᵥ crdH X (X.eX a)) i := by sorry
