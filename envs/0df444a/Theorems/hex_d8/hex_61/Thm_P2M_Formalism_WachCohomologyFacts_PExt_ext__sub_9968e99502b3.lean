-- Prove2me | Theorems.hex_d8.hex_61.Thm_P2M_Formalism_WachCohomologyFacts_PExt_ext__sub_9968e99502b3
-- name    : P2M_Formalism_WachCohomologyFacts_PExt_ext__sub_9968e99502b3
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:54:45.023559+00:00
-- url     : https://prove2.me/theorems/d861d5a0-4f74-4709-8abf-cc8d36c50b63
-- title:
--   P2 M Formalism Wach Cohomology Facts PExt ext  sub 9968e99502b3: P2 M Formalism Wach Cohomology Facts PExt ext  sub 9968e99502b3
-- statement:
--   The P2 M Formalism Wach Cohomology Facts PExt ext  sub 9968e99502b3 construction uses the P2 M Formalism Wach Cohomology Facts PExt ext  sub 9968e99502b3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/CocycleComponentRelation.lean#L64-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/CocycleComponentRelation.lean#L64-L78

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
variable {W}

theorem P2M_Formalism_WachCohomologyFacts_PExt_ext__sub_9968e99502b3 {z : ZMod n → V} (hz : ∀ j, ∃ m ∈ W.N j, z j = B.X • m) (i : ZMod n) :
    ∀ p ∈ NN W i, ∃ p' ∈ NN W i, extMap (W.γ i) E.γ (z i) p - p = B.X • p' := by sorry

alias «Formalism».«WachCohomologyFacts».«PExt».«ext_γsub» := P2M_Formalism_WachCohomologyFacts_PExt_ext__sub_9968e99502b3
