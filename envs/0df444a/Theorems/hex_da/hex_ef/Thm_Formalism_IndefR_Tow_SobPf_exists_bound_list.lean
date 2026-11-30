-- Prove2me | Theorems.hex_da.hex_ef.Thm_Formalism_IndefR_Tow_SobPf_exists_bound_list
-- name    : Formalism.IndefR.Tow.SobPf.exists_bound_list
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:00:24.15316+00:00
-- url     : https://prove2.me/theorems/daef413e-c1d0-5f0a-b1bc-c25e9370d16b
-- title:
--   Sob Pf: exists bound list
-- statement:
--   The Sob Pf construction uses the exists bound list property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/ArvOSobPfAs.lean#L57-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/ArvOSobPfAs.lean#L57-L67

import Definitions.hex_d1.hex_38.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfSt
import Definitions.hex_92.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfAs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult
  MeasureTheory Matrix Filter Topology
open Formalism Formalism.IndefR Formalism.IndefR.Tow Formalism.IndefR.Tow.SobPf

theorem Formalism.IndefR.Tow.SobPf.exists_bound_list {α β : Type*} (S : List α) (A : Set β) (f : α → β → ℝ)
    (h : ∀ a ∈ S, ∃ B : ℝ, ∀ b ∈ A, f a b ≤ B) : ∃ B : ℝ, 0 ≤ B ∧ ∀ a ∈ S, ∀ b ∈ A, f a b ≤ B := by sorry
