-- Prove2me | Theorems.hex_6f.hex_12.Thm_GlobalTheory_CovDom_FrameCrd_col_last
-- name    : GlobalTheory.CovDom.FrameCrd.col_last
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:01:28.021449+00:00
-- url     : https://prove2.me/theorems/6f12a687-f964-5d24-9c85-c7934b0f9dd0
-- title:
--   Frame Crd: col last
-- statement:
--   The Frame Crd construction uses the col last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WordFrameDualTupleGramIntegrality.lean#L42-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WordFrameDualTupleGramIntegrality.lean#L42-L43

import Definitions.hex_2e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Direct
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_da.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeUnimodular
import Definitions.hex_c3.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WordFrameDualTupleGramIntegrality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.PoincareInHH.PoincareSetting GlobalTheory.CovDom
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CovDom GlobalTheory.CovDom.FrameCrd
variable {D : D7} (X : HidaSetting D)

theorem GlobalTheory.CovDom.FrameCrd.col_last (u : D.what₂.Word) : (fun i => Pc X u i (Fin.last D.R.rS)) = crdH X (X.zu u) := by sorry
