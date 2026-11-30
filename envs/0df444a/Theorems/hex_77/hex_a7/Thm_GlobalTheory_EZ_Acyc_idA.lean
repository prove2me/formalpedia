-- Prove2me | Theorems.hex_77.hex_a7.Thm_GlobalTheory_EZ_Acyc_idA
-- name    : GlobalTheory.EZ.Acyc.idA
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:43:39.216373+00:00
-- url     : https://prove2.me/theorems/77a752c3-24ff-53f1-93f7-90d7d609a41a
-- title:
--   Acyc: id A
-- statement:
--   The Acyc construction uses the id A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BisimplicialOperatorChainsAcyclicPositiveDegree.lean#L117-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BisimplicialOperatorChainsAcyclicPositiveDegree.lean#L117-L129

import Mathlib
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTotalBiChains
import Definitions.hex_ed.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwOCommD
import Definitions.hex_e6.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BisimplicialOperatorChainsAcyclicPositiveDegree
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
open GlobalTheory GlobalTheory.EZ GlobalTheory.EZ.Acyc
open GlobalTheory.EZ.AWChain

theorem GlobalTheory.EZ.Acyc.idA {a b p q : ℕ} (f : bo a b ⟶ bo (p + 1) q) :
    H1 f ≫ dT (p + 1 + 1) q (p + 1) q = f - H1 (f ≫ dT (p + 1) q p q) := by sorry
