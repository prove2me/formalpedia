-- Prove2me | Theorems.hex_8d.hex_64.Thm_GlobalTheory_T_isCuspidal_lieAction_of_isCuspForm
-- name    : GlobalTheory.T.isCuspidal_lieAction_of_isCuspForm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:40:45.229029+00:00
-- url     : https://prove2.me/theorems/8d643327-0a3e-5da5-bb46-bdb16ef7ef45
-- title:
--   T: is Cuspidal lie Action of is Cusp Form
-- statement:
--   The T construction uses the is Cuspidal lie Action of is Cusp Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCuspidalLieActionOfIsCuspFormStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCuspidalLieActionOfIsCuspFormStatement.lean#L7-L8

import Mathlib
import Definitions.hex_56.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspidalLieActionOfIsCuspForm
import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_6d.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspidalLieActionOfIsCuspFormStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isCuspidal_lieAction_of_isCuspForm : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (X : GlobalTheory.CuspRep.Lie E a) (φ : GlobalTheory.CuspRep.Sm E a), GlobalTheory.CuspRep.IsCuspForm φ → GlobalTheory.CuspRep.IsCuspidal (GlobalTheory.CuspRep.lie E a X φ).1 := by sorry
