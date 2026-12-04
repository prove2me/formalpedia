-- Prove2me | Theorems.hex_c5.hex_c9.Thm_Formalism_L2_SG_Pf_WuBL_gapAtLeast_of
-- name    : Formalism.L2.SG.Pf.WuBL.gapAtLeast_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T15:44:47.026659+00:00
-- url     : https://prove2.me/theorems/c5c91919-0b4d-5d0c-bbfb-d97df0cec72d
-- title:
--   Wu BL: gap At Least of
-- statement:
--   The Wu BL construction uses the gap At Least of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/WuBLGapPf.lean#L89-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/WuBLGapPf.lean#L89-L97

import Mathlib
import Definitions.hex_fb.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuBesselLoc
import Definitions.hex_82.hex_ac.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuBLGapPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WuBL

theorem Formalism.L2.SG.Pf.WuBL.gapAtLeast_of (R : Ranks) (P : HCParam R)
    (hg : ∀ (j : Fin R.m) (h : j.1 + 1 < R.m), 16 * (R.r : ℚ) ^ 19 ≤ P.b ⟨j.1 + 1, h⟩ - P.b j) :
    Formalism.QuantumDeterminants.GapAtLeast (epsSH R) (lamSH R P) (16 * (R.r : ℝ) ^ 19) := by sorry
