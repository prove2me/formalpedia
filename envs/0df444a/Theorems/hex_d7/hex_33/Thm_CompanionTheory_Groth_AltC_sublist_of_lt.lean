-- Prove2me | Theorems.hex_d7.hex_33.Thm_CompanionTheory_Groth_AltC_sublist_of_lt
-- name    : CompanionTheory.Groth.AltC.sublist_of_lt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:25:57.222428+00:00
-- url     : https://prove2.me/theorems/d7330237-8da2-50f3-96c8-c6b695a3c4bc
-- title:
--   Alt C: sublist of lt
-- statement:
--   The Alt C construction uses the sublist of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/GrothendieckRingPolynomial/AltComb.lean#L114-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/GrothendieckRingPolynomial/AltComb.lean#L114-L116

import Mathlib
import Definitions.hex_55.hex_cd.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_ZelevinskyClassification_ZelevinskyCosets_Imports
import Definitions.hex_c6.hex_f3.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_AltComb
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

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

theorem CompanionTheory.Groth.AltC.sublist_of_lt {l m : List ℕ} (hl : l.Pairwise (· < ·)) (hm : m.Pairwise (· < ·))
    (hs : ∀ x ∈ l, x ∈ m) : l.Sublist m := by sorry
