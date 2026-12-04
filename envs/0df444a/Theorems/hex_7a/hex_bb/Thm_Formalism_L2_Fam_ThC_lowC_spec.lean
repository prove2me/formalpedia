-- Prove2me | Theorems.hex_7a.hex_bb.Thm_Formalism_L2_Fam_ThC_lowC_spec
-- name    : Formalism.L2.Fam.ThC.lowC_spec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:14:25.493809+00:00
-- url     : https://prove2.me/theorems/7abb3f55-b334-5327-a7c5-34cc1de4d3cc
-- title:
--   Th C: low C spec
-- statement:
--   The Th C construction uses the low C spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCP.lean#L86-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCP.lean#L86-L96

import Definitions.hex_ce.hex_ff.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCW
import Definitions.hex_7e.hex_71.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.Inhab Formalism.BasicNotions.Examples₂
variable {D : D7}

theorem Formalism.L2.Fam.ThC.lowC_spec (hW : WittLow D) (V : HSp D) (hV : V.SigOK) (i : ℕ)
    (h : ∃ C : Matrix (Fin V.rank) (Fin i) D.host.E, IsIsoSub V C) : IsWittLower V (lowC V i) i ∧ (lowC V i).SigOK := by sorry
