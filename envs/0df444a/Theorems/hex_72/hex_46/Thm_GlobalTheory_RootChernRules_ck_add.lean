-- Prove2me | Theorems.hex_72.hex_46.Thm_GlobalTheory_RootChernRules_ck_add
-- name    : GlobalTheory.RootChernRules.ck_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:58:04.273107+00:00
-- url     : https://prove2.me/theorems/724608cf-fdb6-5f85-a890-713487f492b2
-- title:
--   Root Chern Rules: ck add
-- statement:
--   The Root Chern Rules construction uses the ck add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDividedDifference.lean#L45-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDividedDifference.lean#L45-L70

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

theorem GlobalTheory.RootChernRules.ck_add (hc : ∀ (E E' : Z.VDiv) (a : Z.Ch), Z.capDeg E (Z.cD E' * a) = Z.capDeg E' (Z.cD E * a))
    {r : ℕ} (P P' P'' : FPair Z r) (h1 : P'.x = P.x') (h2 : P''.x = P.x) (h3 : P''.x' = P'.x')
    (h4 : ∀ i, P''.Dv i = P.Dv i + P'.Dv i) (k : ℕ) (Q : Z.Ch) :
    ck P'' k Q = ck P k Q + ck P' k Q := by sorry
