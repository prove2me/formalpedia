-- Prove2me | Theorems.hex_52.hex_8c.Thm_Formalism_MainNotions_N_Ln17_padicValNat_eq_card_dvd_pows
-- name    : Formalism.MainNotions.N.Ln17.padicValNat_eq_card_dvd_pows
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:41:02.737579+00:00
-- url     : https://prove2.me/theorems/528c7cb6-3421-5dcd-a1e9-22a4b8367594
-- title:
--   Ln17: padic Val Nat eq card dvd pows
-- statement:
--   The Ln17 construction uses the padic Val Nat eq card dvd pows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/SumPadicValIntWindowLe.lean#L11-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/SumPadicValIntWindowLe.lean#L11-L30

import Mathlib
import Definitions.hex_33.hex_64.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsGaloisExtendingAlgHom
import Definitions.hex_0d.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsSumPadicValIntWindowEq
import Definitions.hex_83.hex_57.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_SumPadicValIntWindowLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln17

theorem Formalism.MainNotions.N.Ln17.padicValNat_eq_card_dvd_pows (l : ℕ) (hl : 2 ≤ l) (N b : ℕ) (hN : N ≠ 0) (hb : N < l ^ b) :
    padicValNat l N = ((Ico 1 b).filter (fun i => l ^ i ∣ N)).card := by sorry
