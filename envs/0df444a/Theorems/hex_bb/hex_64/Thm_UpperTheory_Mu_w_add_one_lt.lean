-- Prove2me | Theorems.hex_bb.hex_64.Thm_UpperTheory_Mu_w_add_one_lt
-- name    : UpperTheory.Mu.w_add_one_lt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:35:31.967314+00:00
-- url     : https://prove2.me/theorems/bb6478b8-2929-5d38-af4d-7159d563f3c5
-- title:
--   Mu: w add one lt
-- statement:
--   The Mu construction uses the w add one lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/RootsOfUnity/WAddOneLtOfDvd.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/RootsOfUnity/WAddOneLtOfDvd.lean#L21-L26

import Definitions.hex_66.hex_8b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_NuRecord
import Definitions.hex_8c.hex_62.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_WAddOneLtOfDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions
open UpperTheory UpperTheory.Mu
variable {R : Ranks} (H : Host R)

theorem UpperTheory.Mu.w_add_one_lt {p : ℕ} (hp : 1 < p) (r : ℕ) (h : p % (r * (H.QS * H.q * H.d)) = 1) :
    Units.torsionOrder H.E + 1 < p := by sorry
