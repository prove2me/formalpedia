-- Prove2me | Theorems.hex_b3.hex_fe.Thm_GlobalTheory_MinkowskiExact_exp_eq
-- name    : GlobalTheory.MinkowskiExact.exp_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:49:54.128979+00:00
-- url     : https://prove2.me/theorems/b3fe657d-fa28-484d-a444-2f846f54c442
-- title:
--   Minkowski Exact: exp eq
-- statement:
--   The Minkowski Exact construction uses the exp eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardDvdSumTracePow.lean#L189-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardDvdSumTracePow.lean#L189-L197

import Mathlib
import Definitions.hex_bf.hex_8b.Def_Formalism_FlagUnipotentLattices_MemOfOrthogonalAnisotropic
import Definitions.hex_26.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardFiniteSubgroupGLIntDvd
import Definitions.hex_10.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardDvdSumTracePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MinkowskiExact
open Polynomial

theorem GlobalTheory.MinkowskiExact.exp_eq (n p : ℕ) (hp : p.Prime) :
    n / (p - 1) + padicValNat p (n / (p - 1)).factorial = Formalism.HermitianLatticeCounting.S6.minkowskiExp n p := by sorry
