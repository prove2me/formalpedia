-- Prove2me | Theorems.hex_63.hex_b2.Thm_GlobalTheory_RootChernRules_ck_scalar
-- name    : GlobalTheory.RootChernRules.ck_scalar
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:58:03.425197+00:00
-- url     : https://prove2.me/theorems/63b2e9f5-c897-594e-8918-a929aecc7951
-- title:
--   Root Chern Rules: ck scalar
-- statement:
--   The Root Chern Rules construction uses the ck scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDividedDifference.lean#L72-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDividedDifference.lean#L72-L83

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
variable {Z : ITh}

theorem GlobalTheory.RootChernRules.ck_scalar {r : ℕ} (P : FPair Z r) (v : ℚ) (h : ∀ i, P.Dv i = v • Z.divP) (k : ℕ) (Q : Z.Ch) :
    ck P k Q = (k : ℚ) * v * Z.capDeg Z.divP ((∑ i, Z.c1 (P.x i) ^ (k - 1)) * Q) := by sorry
