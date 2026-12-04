-- Prove2me | Theorems.hex_cf.hex_48.Thm_Formalism_L2_SG_Pf_goodSRest_of_loc
-- name    : Formalism.L2.SG.Pf.goodSRest_of_loc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:02:53.696436+00:00
-- url     : https://prove2.me/theorems/cf481ea7-cd24-5cde-a4b0-c78bed5753c4
-- title:
--   Pf: good SRest of loc
-- statement:
--   The Pf construction uses the good SRest of loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/ChoiceFinal.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/ChoiceFinal.lean#L17-L22

import Mathlib
import Definitions.hex_90.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_L2SGPhiOfNeZeroAndLtInfty
import Definitions.hex_6b.hex_0b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuBLReproPf
import Definitions.hex_98.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_L2RightTranslationThm
import Definitions.hex_82.hex_ac.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuBLGapPf
import Definitions.hex_80.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ChoiceFinal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf

theorem Formalism.L2.SG.Pf.goodSRest_of_loc {D : D7} {X : HidaSetting D} {θ : ℝ} {C : Choice X θ} (hLF : LocFactor C) (hB : WuBessel C)
    (u u' : D.what₂.Word) (τ : D.what₂.Tau)
    (hsm : v0Of C τ ∈ smoothVecs (k := D.R.k) (r := D.R.rS) (sigB X (C.Q τ) (C.Qi τ) τ))
    (hT : Formalism.BasicNotions.dsigTie D) : GoodSRest hB u u' τ := by sorry
