-- Prove2me | Theorems.hex_5c.hex_90.Thm_Formalism_L2_Fam_ThC_inf_ext
-- name    : Formalism.L2.Fam.ThC.inf_ext
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T13:02:16.341859+00:00
-- url     : https://prove2.me/theorems/5c90bd0f-916c-59bd-8627-7bfd8569bf7d
-- title:
--   Th C: inf ext
-- statement:
--   The Th C construction uses the inf ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCJ.lean#L120-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCJ.lean#L120-L125

import Definitions.hex_50.hex_25.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCN
import Definitions.hex_16.hex_8a.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCJ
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
variable {D : D7}

theorem Formalism.L2.Fam.ThC.inf_ext {V : HSp D} {g h : GA D V} (hg : g ∈ GinfC V) (hh : h ∈ GinfC V)
    (e : ∀ τ, (mt V g).map (cmpAt D τ) = (mt V h).map (cmpAt D τ)) : g = h := by sorry
