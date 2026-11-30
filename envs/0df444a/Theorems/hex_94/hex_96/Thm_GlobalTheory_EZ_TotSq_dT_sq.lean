-- Prove2me | Theorems.hex_94.hex_96.Thm_GlobalTheory_EZ_TotSq_dT_sq
-- name    : GlobalTheory.EZ.TotSq.dT_sq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:24:42.738398+00:00
-- url     : https://prove2.me/theorems/9496ce63-ceb5-5c82-9525-039ba2a37447
-- title:
--   Tot Sq: d T sq
-- statement:
--   The Tot Sq construction uses the d T sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DTCompDT.lean#L146-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DTCompDT.lean#L146-L148

import Mathlib
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTotalBiChains
import Definitions.hex_60.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DTCompDT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits Opposite AlgebraicTopology GlobalTheory.EZ
noncomputable section
open GlobalTheory GlobalTheory.EZ GlobalTheory.EZ.TotSq

theorem GlobalTheory.EZ.TotSq.dT_sq (a b c d : ℕ) (_h : c + d + 2 = a + b) :
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (c + d + 1), dT a b x.1 x.2 ≫ dT x.1 x.2 c d = 0 := by sorry
