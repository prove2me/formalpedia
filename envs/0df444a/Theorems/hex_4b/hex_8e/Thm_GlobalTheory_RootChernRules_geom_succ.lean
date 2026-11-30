-- Prove2me | Theorems.hex_4b.hex_8e.Thm_GlobalTheory_RootChernRules_geom_succ
-- name    : GlobalTheory.RootChernRules.geom_succ
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:39:56.312972+00:00
-- url     : https://prove2.me/theorems/4b8e48c3-d96d-5e0c-8b28-071d65183939
-- title:
--   Root Chern Rules: geom succ
-- statement:
--   The Root Chern Rules construction uses the geom succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDividedDifference.lean#L12-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDividedDifference.lean#L12-L21

import Mathlib
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_41.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedDifference
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV
open GlobalTheory GlobalTheory.RootChernRules
variable {R : Type*} [CommRing R]

theorem GlobalTheory.RootChernRules.geom_succ (k : ℕ) (a b : R) :
    ∑ i ∈ Finset.range (k + 1), a ^ i * b ^ (k + 1 - 1 - i) =
      a ^ k + b * ∑ i ∈ Finset.range k, a ^ i * b ^ (k - 1 - i) := by sorry
