-- Prove2me | Theorems.hex_bb.hex_5c.Thm_GlobalTheory_IndLineGL_CellCharNe_sums
-- name    : GlobalTheory.IndLineGL.CellCharNe.sums
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:57:08.183197+00:00
-- url     : https://prove2.me/theorems/bb5c1e26-fed5-5c98-8028-fc44f62183a2
-- title:
--   Cell Char Ne: sums
-- statement:
--   The Cell Char Ne construction uses the sums property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellCharacterDistinct.lean#L45-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellCharacterDistinct.lean#L45-L58

import Mathlib
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothDetPair
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_23.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellCharacterDistinct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.IndLineGL
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.IndLineGL GlobalTheory.IndLineGL.CellCharNe
open GlobalTheory.SplitWeil
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.IndLineGL.CellCharNe.sums {a a' m : ℕ} (b : SizeMatrix (Two (Fin a) (Fin a')) (fun j : Fin 3 => Fin (blk3 m j))) :
    b.1 false 0 + b.1 true 0 = 1 ∧ b.1 false 1 + b.1 true 1 = m ∧ b.1 false 2 + b.1 true 2 = 1 ∧
      b.1 false 0 + b.1 false 1 + b.1 false 2 = a ∧ b.1 true 0 + b.1 true 1 + b.1 true 2 = a' := by sorry
