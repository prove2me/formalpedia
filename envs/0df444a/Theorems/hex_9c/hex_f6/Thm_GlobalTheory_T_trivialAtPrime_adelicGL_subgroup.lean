-- Prove2me | Theorems.hex_9c.hex_f6.Thm_GlobalTheory_T_trivialAtPrime_adelicGL_subgroup
-- name    : GlobalTheory.T.trivialAtPrime_adelicGL_subgroup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:13:00.152+00:00
-- url     : https://prove2.me/theorems/9cf6867b-c6ab-5e48-9c85-c2ee3fd14bad
-- title:
--   T: trivial At Prime adelic GL subgroup
-- statement:
--   The T construction uses the trivial At Prime adelic GL subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TrivialAtPrimeAdelicGLSubgroupStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TrivialAtPrimeAdelicGLSubgroupStatement.lean#L7-L8

import Mathlib
import Definitions.hex_fe.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TrivialAtPrimeAdelicGLSubgroup
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_5e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TrivialAtPrimeAdelicGLSubgroupStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.InertSign
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.trivialAtPrime_adelicGL_subgroup : ∀ (D : D7) (n q : ℕ), q.Prime → TrivAt D q (1 : GL (Fin n) (AE D)) ∧ (∀ g h : GL (Fin n) (AE D), TrivAt D q g → TrivAt D q h → TrivAt D q (g * h)) ∧ ∀ g : GL (Fin n) (AE D), TrivAt D q g → TrivAt D q g⁻¹ := by sorry
