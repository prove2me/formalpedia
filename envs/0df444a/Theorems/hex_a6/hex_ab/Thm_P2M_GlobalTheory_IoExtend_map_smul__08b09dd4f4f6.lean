-- Prove2me | Theorems.hex_a6.hex_ab.Thm_P2M_GlobalTheory_IoExtend_map_smul__08b09dd4f4f6
-- name    : P2M_GlobalTheory_IoExtend_map_smul__08b09dd4f4f6
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:30:59.168152+00:00
-- url     : https://prove2.me/theorems/a6abc326-a5ff-544e-a567-aaa4a002af8f
-- title:
--   P2 M Global Theory Io Extend map smul  08b09dd4f4f6: P2 M Global Theory Io Extend map smul  08b09dd4f4f6
-- statement:
--   The P2 M Global Theory Io Extend map smul  08b09dd4f4f6 construction uses the P2 M Global Theory Io Extend map smul  08b09dd4f4f6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VectorValuedLiftFieldChange.lean#L41-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VectorValuedLiftFieldChange.lean#L41-L42

import Mathlib
import Definitions.hex_02.hex_70.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LeCovCoeff
import Definitions.hex_65.hex_22.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPinsRec
import Definitions.hex_46.hex_23.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MemOfForallLocP
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
import Definitions.hex_73.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FFVMap
import Definitions.hex_54.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorValuedLiftFieldChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.FieldBC
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IoExtend
variable {K K' : Type} [Field K] [Field K'] (j : K →+* K') {σ τ : Type}

theorem P2M_GlobalTheory_IoExtend_map_smul__08b09dd4f4f6 (a : K) (Q : MvPolynomial σ K) : map j (a • Q) = j a • map j Q := by sorry

alias «GlobalTheory».«IoExtend».«map_smul'» := P2M_GlobalTheory_IoExtend_map_smul__08b09dd4f4f6
