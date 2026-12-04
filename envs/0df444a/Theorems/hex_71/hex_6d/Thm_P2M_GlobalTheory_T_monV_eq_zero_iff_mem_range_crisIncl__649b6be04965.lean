-- Prove2me | Theorems.hex_71.hex_6d.Thm_P2M_GlobalTheory_T_monV_eq_zero_iff_mem_range_crisIncl__649b6be04965
-- name    : P2M_GlobalTheory_T_monV_eq_zero_iff_mem_range_crisIncl__649b6be04965
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:50:27.341884+00:00
-- url     : https://prove2.me/theorems/716da62d-461f-5a16-be38-1ed1575ffd08
-- title:
--   P2 M Global Theory T mon V eq zero iff mem range cris Incl  649b6be04965: P2 M Global Theory T mon V eq zero iff mem range cris Incl  649b6be04965
-- statement:
--   The P2 M Global Theory T mon V eq zero iff mem range cris Incl  649b6be04965 construction uses the P2 M Global Theory T mon V eq zero iff mem range cris Incl  649b6be04965 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonVEqZeroIffExistsCrisInclStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonVEqZeroIffExistsCrisInclStatement.lean#L8-L9

import Mathlib
import Definitions.hex_0f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonVEqZeroIffExistsCrisIncl
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_84.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonVEqZeroIffExistsCrisInclStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N GlobalTheory.Pst GlobalTheory.PMon TensorProduct Module
open scoped Formalism.Per
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_monV_eq_zero_iff_mem_range_crisIncl__649b6be04965 : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (V : Type) [AddCommGroup V] [Module ℚ_[l] V] (z : V ⊗[ℚ_[l]] Bst P), monV P ℚ_[l] V z = 0 ↔ ∃ w, crisIncl P ℚ_[l] V w = z := by sorry

alias «GlobalTheory».«T».«monV_eq_zero_iff_mem_range_crisIncl'» := P2M_GlobalTheory_T_monV_eq_zero_iff_mem_range_crisIncl__649b6be04965
