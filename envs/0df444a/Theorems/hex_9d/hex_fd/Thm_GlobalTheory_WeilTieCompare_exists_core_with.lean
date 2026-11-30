-- Prove2me | Theorems.hex_9d.hex_fd.Thm_GlobalTheory_WeilTieCompare_exists_core_with
-- name    : GlobalTheory.WeilTieCompare.exists_core_with
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T17:20:02.790312+00:00
-- url     : https://prove2.me/theorems/9dfdbfff-8bae-4f19-9cdd-1fd2fb82db50
-- title:
--   Weil Tie Compare: exists core with
-- statement:
--   The Weil Tie Compare construction uses the exists core with property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/OffCharsSeparates.lean#L351-L401
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/OffCharsSeparates.lean#L351-L401

import Mathlib
import Definitions.hex_d6.hex_75.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ThetaContinuous
import Definitions.hex_08.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OffCharsSeparates
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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

theorem GlobalTheory.WeilTieCompare.exists_core_with (Wl : WeilTied D X T) (hm : ExactModulus Wl) (hc : Converges Wl)
    {P : ∀ A B : HSp D, (X.Sch A B → WA A B → ℂ) → Prop} (he : EqualRankWith T Wl.ψ P) :
    ∃ C : SplittingKernelQuotients.Core T, Match Wl C ∧
      ∀ (A B : HSp D) (hr : A.rank = B.rank), P A B fun Φ => (C.eUp A B hr.le Φ : WA A B → ℂ) := by sorry
