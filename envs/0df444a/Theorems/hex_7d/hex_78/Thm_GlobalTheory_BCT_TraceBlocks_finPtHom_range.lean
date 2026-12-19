-- Prove2me | Theorems.hex_7d.hex_78.Thm_GlobalTheory_BCT_TraceBlocks_finPtHom_range
-- name    : GlobalTheory.BCT.TraceBlocks.finPtHom_range
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T16:57:43.151804+00:00
-- url     : https://prove2.me/theorems/7d78dd20-9f95-572a-8212-bb11c7dc17d6
-- title:
--   Trace Blocks: fin Pt Hom range
-- statement:
--   The Trace Blocks construction uses the fin Pt Hom range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeTraceVectorValuedEqFiniteKernelSum.lean#L112-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeTraceVectorValuedEqFiniteKernelSum.lean#L112-L122

import Mathlib
import Definitions.hex_04.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPtHomApply
import Definitions.hex_af.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeOperatorTestFamilyPreservesLevelForms
import Definitions.hex_bc.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenProductOfLocalLevelsUnitaryStatement
import Definitions.hex_54.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeOperatorPreservesEquivariantRightInvariantStatement
import Definitions.hex_1a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivariantDoubleCosetSectionMemEquivariantStatement
import Definitions.hex_7e.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivariantFunctionEqFinsumDoubleCosetSectionsStatement
import Definitions.hex_50.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeOperatorEquivariantDoubleCosetSectionBasePoStatement
import Definitions.hex_69.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteRationalPointsConjInSupportStatement
import Definitions.hex_66.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteProductOfLocalFunctionsUnitaryNeZeroStatement
import Definitions.hex_5d.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDoubleCosetDefiniteUnitaryRationalOfIsOpenStatement
import Definitions.hex_03.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDefiniteUnitaryRationalInfConjLevelTer
import Definitions.hex_55.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeTraceVectorValuedEqFiniteKernelSum
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.TraceBlocks
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.BCT.TraceBlocks.finPtHom_range : (finPtHom (E := E) (n := n)).range = ratFinU E n := by sorry
