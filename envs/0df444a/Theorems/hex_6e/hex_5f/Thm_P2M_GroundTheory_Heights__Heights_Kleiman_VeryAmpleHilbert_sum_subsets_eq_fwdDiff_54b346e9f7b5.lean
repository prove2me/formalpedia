-- Prove2me | Theorems.hex_6e.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleHilbert_sum_subsets_eq_fwdDiff_54b346e9f7b5
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleHilbert_sum_subsets_eq_fwdDiff_54b346e9f7b5
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:35:02.17812+00:00
-- url     : https://prove2.me/theorems/6e5f8c78-7fa1-5c5a-955a-0006c63e87d0
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Very Ample Hilbert sum subsets eq fwd Diff 54b346e9f7b5: P2 M Ground Theory Heights  Heights Kleiman Very Ample Hilbert sum subsets eq fwd Diff 54b346e9f7b5
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Very Ample Hilbert sum subsets eq fwd Diff 54b346e9f7b5 construction uses the P2 M Ground Theory Heights  Heights Kleiman Very Ample Hilbert sum subsets eq fwd Diff 54b346e9f7b5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PVeryAmpleHilbert.lean#L63-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PVeryAmpleHilbert.lean#L63-L69

import Mathlib
import Definitions.hex_de.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_VeryAmpleHilbertSt
import Definitions.hex_36.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_VeryAmpleSnapperSt
import Definitions.hex_85.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RestrLenPrimeOfEqFinrank
import Definitions.hex_c1.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmpleHilbert
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open Filter
noncomputable section
universe u w
open GroundTheory.Heights₂.Heights.Kleiman.VeryAmpleHilbert

theorem P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleHilbert_sum_subsets_eq_fwdDiff_54b346e9f7b5 (e : ℕ) (f : ℚ → ℚ) :
    ∑ T : Finset (Fin e), (-1 : ℚ) ^ (e - T.card) * f T.card = (fwdDiff 1)^[e] f 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«VeryAmpleHilbert».«sum_subsets_eq_fwdDiff» := P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleHilbert_sum_subsets_eq_fwdDiff_54b346e9f7b5
