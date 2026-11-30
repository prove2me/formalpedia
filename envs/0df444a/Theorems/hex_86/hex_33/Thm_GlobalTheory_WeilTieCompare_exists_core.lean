-- Prove2me | Theorems.hex_86.hex_33.Thm_GlobalTheory_WeilTieCompare_exists_core
-- name    : GlobalTheory.WeilTieCompare.exists_core
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T17:08:10.107452+00:00
-- url     : https://prove2.me/theorems/8633eb41-23ab-569e-8ad4-f9792c06cbe6
-- title:
--   Weil Tie Compare: exists core
-- statement:
--   The Weil Tie Compare construction uses the exists core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/OffCharsSeparates.lean#L403-L406
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/OffCharsSeparates.lean#L403-L406

import Mathlib
import Definitions.hex_d6.hex_75.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ThetaContinuous
import Definitions.hex_08.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OffCharsSeparates
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct
open GlobalTheory GlobalTheory.WeilTieCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {X : ThetaX D} {T : ThetaTied D X}

theorem GlobalTheory.WeilTieCompare.exists_core (Wl : WeilTied D X T) (hm : ExactModulus Wl) (hc : Converges Wl) (he : EqualRank T Wl.ψ) :
    ∃ C : SplittingKernelQuotients.Core T, Match Wl C := by sorry
