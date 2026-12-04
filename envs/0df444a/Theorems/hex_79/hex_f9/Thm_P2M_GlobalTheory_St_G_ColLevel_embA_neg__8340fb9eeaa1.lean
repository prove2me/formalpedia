-- Prove2me | Theorems.hex_79.hex_f9.Thm_P2M_GlobalTheory_St_G_ColLevel_embA_neg__8340fb9eeaa1
-- name    : P2M_GlobalTheory_St_G_ColLevel_embA_neg__8340fb9eeaa1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:58:52.787823+00:00
-- url     : https://prove2.me/theorems/79f95b74-e716-51bd-bd81-0fda21271f97
-- title:
--   P2 M Global Theory St G Col Level emb A neg  8340fb9eeaa1: P2 M Global Theory St G Col Level emb A neg  8340fb9eeaa1
-- statement:
--   The P2 M Global Theory St G Col Level emb A neg  8340fb9eeaa1 construction uses the P2 M Global Theory St G Col Level emb A neg  8340fb9eeaa1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MemColumnLevelIffMemLinkedFrameLevel.lean#L175-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MemColumnLevelIffMemLinkedFrameLevel.lean#L175-L177

import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_66.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FrLink
import Definitions.hex_ac.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicColumnLatticeEqSpanPartTransportedFrameStatement
import Definitions.hex_11.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCoprimeProjectionAdelicLatticeIntoColumnsStatement
import Definitions.hex_46.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnsGroupFixesAdelicLatticeIffColumnsLatticeStatement
import Definitions.hex_3b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemColumnLevelIffMemLinkedFrameLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.ColLevel
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V)
  (ιA : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F ≃+* D.host.E ⊗[D.host.F] Ad D.host.F)

theorem P2M_GlobalTheory_St_G_ColLevel_embA_neg__8340fb9eeaa1 (x : Fin (D.R.N 0) → D.host.E ⊗[D.host.F] Ad D.host.F) :
    embA X wt ιA (-x) = -embA X wt ιA x := by sorry

alias «GlobalTheory».«St».«G».«ColLevel».«embA_neg'» := P2M_GlobalTheory_St_G_ColLevel_embA_neg__8340fb9eeaa1
