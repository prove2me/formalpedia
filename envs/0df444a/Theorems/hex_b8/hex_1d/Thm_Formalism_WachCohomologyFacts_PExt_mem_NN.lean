-- Prove2me | Theorems.hex_b8.hex_1d.Thm_Formalism_WachCohomologyFacts_PExt_mem_NN
-- name    : Formalism.WachCohomologyFacts.PExt.mem_NN
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:54:38.754526+00:00
-- url     : https://prove2.me/theorems/b81de657-1ca8-4c6a-8845-9613d74ddb5e
-- title:
--   PExt: mem NN
-- statement:
--   The PExt construction uses the mem NN property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/CocycleComponentRelation.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/CocycleComponentRelation.lean#L37-L39

import Definitions.hex_22.hex_df.Def_Formalism_FrobeniusContraction_Statement
import Definitions.hex_42.hex_2c.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_CocycleComponentRelation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.WachCohomologyFacts Formalism.WachCohomologyFacts.PExt
open Formalism.WachCohomologyFacts
variable {O A AA : Type} [CommRing O] [CommRing A] [Algebra O A] [CommRing AA] [Algebra O AA]
  [Algebra A AA] [IsScalarTower O A AA]
variable {V : Type} [AddCommGroup V] [Module AA V] [Module A V] [IsScalarTower A AA V]
  [Module O V] [IsScalarTower O AA V]
variable {B : Base O A} {E : Amb B AA} {n : ℕ} (W : WachDatum E n V)

theorem Formalism.WachCohomologyFacts.PExt.mem_NN (i : ZMod n) (p : V × AA) :
    p ∈ NN W i ↔ p.1 ∈ W.N i ∧ ∃ a0 : A, algebraMap A AA a0 = p.2 := by sorry
