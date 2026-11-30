-- Prove2me | Theorems.hex_74.hex_87.Thm_GlobalTheory_SignedHC_GridData_two_le_sub_of_mem_parD0_of_lt
-- name    : GlobalTheory.SignedHC.GridData.two_le_sub_of_mem_parD0_of_lt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:58:11.253703+00:00
-- url     : https://prove2.me/theorems/7487727c-f07e-51c8-868c-170c4e18f228
-- title:
--   Grid Data: two le sub of mem par D0 of lt
-- statement:
--   The Grid Data construction uses the two le sub of mem par D0 of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ParametersSpacingAndGap.lean#L151-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ParametersSpacingAndGap.lean#L151-L191

import Mathlib
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Definitions.hex_9c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParametersSpacingAndGap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Theta
open GlobalTheory GlobalTheory.SignedHC GlobalTheory.SignedHC.GridData
variable {G : GridData}

theorem GlobalTheory.SignedHC.GridData.two_le_sub_of_mem_parD0_of_lt {H : ℝ} (hH : 2 ≤ H) (hv : ∀ i, 2 ≤ i → i < G.k → G.v (i + 1) + 2 ≤ G.v i)
    (hvb : 2 ≤ G.v G.k + G.b 1) (hb : ∀ l, 1 ≤ l → l < G.m → (G.b l : ℝ) + H ≤ G.b (l + 1)) :
    ∀ x ∈ G.parD0, ∀ y ∈ G.parD0, ((y.1 : ℚ) : ℝ) < x.1 → 2 ≤ ((x.1 : ℚ) : ℝ) - y.1 := by sorry
