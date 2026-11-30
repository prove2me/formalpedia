-- Prove2me | Theorems.hex_5b.hex_4c.Thm_UpperTheory_N_Num_s0_eq
-- name    : UpperTheory.N.Num.s0_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:27:14.740972+00:00
-- url     : https://prove2.me/theorems/5b4c1ffb-c8bb-53a3-890d-1dd8a70a2224
-- title:
--   Num: s0 eq
-- statement:
--   The Num construction uses the s0 eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/NumParameters.lean#L87-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/NumParameters.lean#L87-L89

import Mathlib
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_2e.hex_ba.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumParameters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism Formalism.BasicNotions
open UpperTheory UpperTheory.N UpperTheory.N.Num
variable {D : D7}

theorem UpperTheory.N.Num.s0_eq (i : D.nd.Loc) (hs : D.nd.l i ∈ D.host.small) (h2 : D.nd.l i ≠ 2) :
    D.nd.s0 i = max 1 (D.host.condN.factorization (D.nd.l i)) := by sorry
