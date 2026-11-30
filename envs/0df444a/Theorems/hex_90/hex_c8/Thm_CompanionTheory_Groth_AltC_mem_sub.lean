-- Prove2me | Theorems.hex_90.hex_c8.Thm_CompanionTheory_Groth_AltC_mem_sub
-- name    : CompanionTheory.Groth.AltC.mem_sub
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:25:57.658442+00:00
-- url     : https://prove2.me/theorems/90c8bbbe-8ab9-51fd-9c46-0059fd1a1d4b
-- title:
--   Alt C: mem sub
-- statement:
--   The Alt C construction uses the mem sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/GrothendieckRingPolynomial/AltComb.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/GrothendieckRingPolynomial/AltComb.lean#L27-L30

import Mathlib
import Definitions.hex_55.hex_cd.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_ZelevinskyClassification_ZelevinskyCosets_Imports
import Definitions.hex_c6.hex_f3.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_AltComb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Zc.Cos
open CompanionTheory CompanionTheory.Groth CompanionTheory.Groth.AltC

theorem CompanionTheory.Groth.AltC.mem_sub {α : Type*} {h : ℕ} (W : List α) (c : Fin W.length → Fin h) (i : Fin h) (x : α) :
    x ∈ sub W c i ↔ ∃ p, c p = i ∧ W.get p = x := by sorry
