-- Prove2me | Theorems.hex_c7.hex_a9.Thm_UpperTheory_V_Fr_PF_span_mul
-- name    : UpperTheory.V.Fr.PF.span_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:27:55.76421+00:00
-- url     : https://prove2.me/theorems/c7a9ef52-bb17-4b05-9b61-9fff4eac5bc7
-- title:
--   PF: span mul
-- statement:
--   The PF construction uses the span mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/EntryMod.lean#L7-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/EntryMod.lean#L7-L14

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_6c.hex_7e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_EntryMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.Fr UpperTheory.V.Fr.PF

theorem UpperTheory.V.Fr.PF.span_mul {G C A : Type} [Monoid G] [CommRing C] [Ring A] [Algebra C A] (r : G →* A) {a b : A}
    (ha : a ∈ Submodule.span C (Set.range r)) (hb : b ∈ Submodule.span C (Set.range r)) :
    a * b ∈ Submodule.span C (Set.range r) := by sorry
