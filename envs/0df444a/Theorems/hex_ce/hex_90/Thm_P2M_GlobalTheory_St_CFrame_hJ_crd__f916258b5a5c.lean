-- Prove2me | Theorems.hex_ce.hex_90.Thm_P2M_GlobalTheory_St_CFrame_hJ_crd__f916258b5a5c
-- name    : P2M_GlobalTheory_St_CFrame_hJ_crd__f916258b5a5c
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:50:19.496648+00:00
-- url     : https://prove2.me/theorems/ce909052-35ff-5b1d-ad00-445285aaf2ba
-- title:
--   P2 M Global Theory St CFrame h J crd  f916258b5a5c: P2 M Global Theory St CFrame h J crd  f916258b5a5c
-- statement:
--   The P2 M Global Theory St CFrame h J crd  f916258b5a5c construction uses the P2 M Global Theory St CFrame h J crd  f916258b5a5c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsOrthonormalFrameComplementRealPlaces.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsOrthonormalFrameComplementRealPlaces.lean#L38-L40

import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_be.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameComplementChangeOfBasis
import Definitions.hex_6c.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnWittFrameBasisBlockGramStatement
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_6a.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalFrameComplementRealPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.St GlobalTheory.St.CFrame
variable {D : D7} (X : HidaSetting D)

theorem P2M_GlobalTheory_St_CFrame_hJ_crd__f916258b5a5c (v : InfinitePlace X.B.I.F) (a b : (VS D).V) :
    hJ (X.B.I.ε v) (rv X.B.I v (X.crd a)) (rv X.B.I v (X.crd b)) = X.B.I.φ v (X.ιE.symm ((VS D).hT a b)) := by sorry

alias «GlobalTheory».«St».«CFrame».«hJ_crd'» := P2M_GlobalTheory_St_CFrame_hJ_crd__f916258b5a5c
