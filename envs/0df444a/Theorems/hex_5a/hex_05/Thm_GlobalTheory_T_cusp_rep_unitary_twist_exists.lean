-- Prove2me | Theorems.hex_5a.hex_05.Thm_GlobalTheory_T_cusp_rep_unitary_twist_exists
-- name    : GlobalTheory.T.cusp_rep_unitary_twist_exists
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:26:16.623002+00:00
-- url     : https://prove2.me/theorems/5a05da19-77ff-5046-b44d-c52e5d3e7b7f
-- title:
--   T: cusp rep unitary twist exists
-- statement:
--   The T construction uses the cusp rep unitary twist exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspRepUnitaryTwistExistsStatement.lean#L7-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspRepUnitaryTwistExistsStatement.lean#L7-L9

import Mathlib
import Definitions.hex_c4.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspRepUnitaryTwistExists
import Mathlib
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_a0.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspRepUnitaryTwistExistsStatement
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cusp_rep_unitary_twist_exists : ∀ (E : Type) [Field E] [NumberField E] [NumberField.IsTotallyComplex E] (a : ℕ) (π : GlobalTheory.CuspRep.CG E a), 1 ≤ a →
    ∃ ν : Formalism.L2.Host.HChar E, (∀ w, ν.UnrAt w) ∧ (π.twist ν).IsUnitary := by sorry
