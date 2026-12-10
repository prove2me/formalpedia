-- Prove2me | Theorems.hex_97.hex_18.Thm_P2M_GlobalTheory_CuspStabFin_isCuspForm_act__3cc2086f1ef1
-- name    : P2M_GlobalTheory_CuspStabFin_isCuspForm_act__3cc2086f1ef1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T05:35:20.141218+00:00
-- url     : https://prove2.me/theorems/97189139-0ce9-5fb1-92ac-84138233e3bd
-- title:
--   P2 M Global Theory Cusp Stab Fin is Cusp Form act  3cc2086f1ef1: P2 M Global Theory Cusp Stab Fin is Cusp Form act  3cc2086f1ef1
-- statement:
--   The P2 M Global Theory Cusp Stab Fin is Cusp Form act  3cc2086f1ef1 construction uses the P2 M Global Theory Cusp Stab Fin is Cusp Form act  3cc2086f1ef1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCuspFormOperatorAct.lean#L83-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCuspFormOperatorAct.lean#L83-L160

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_69.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemZalgCommuteCompactRepStatement
import Definitions.hex_83.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemZalgCommuteLieActionStatement
import Definitions.hex_7e.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalSpanCompactOrbitLieDerivativeStatement
import Definitions.hex_fd.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieGrowthOfFinite
import Definitions.hex_6d.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspidalLieActionOfIsCuspFormStatement
import Definitions.hex_01.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspFormOperatorAct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep
noncomputable section
open GlobalTheory GlobalTheory.CuspStabFin
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem P2M_GlobalTheory_CuspStabFin_isCuspForm_act__3cc2086f1ef1 (hP : GlobalTheory.Published.AutomorphicFormsFiniteGL) (o : Op E a) (φ : Sm E a) (h : IsCuspForm φ) : IsCuspForm (act o φ) := by sorry

alias «GlobalTheory».«CuspStabFin».«isCuspForm_act'» := P2M_GlobalTheory_CuspStabFin_isCuspForm_act__3cc2086f1ef1
