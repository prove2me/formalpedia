-- Prove2me | Theorems.hex_c7.hex_86.Thm_Formalism_L2_Fam_ThC_intC_eq
-- name    : Formalism.L2.Fam.ThC.intC_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:56:34.458265+00:00
-- url     : https://prove2.me/theorems/c7869201-2106-4441-b8e7-eeb018e1ace1
-- title:
--   Th C: int C eq
-- statement:
--   The Th C construction uses the int C eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCF.lean#L410-L418
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCF.lean#L410-L418

import Definitions.hex_63.hex_39.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCB
import Definitions.hex_7a.hex_a1.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraTheta
import Definitions.hex_b2.hex_d1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_BaseFormAnisotropicOrthogonalSingle
import Definitions.hex_73.hex_c0.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCF
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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

theorem Formalism.L2.Fam.ThC.intC_eq (hE : VolEx D) (hU : VolU D) {V : HSp D} (hV : V.SigOK) {μ : Measure (GA D V)} {𝓕 : Set (GA D V)}
    (h : IsVolPair D V μ 𝓕) (f : GA D V → ℂ) (hf : ∀ γ ∈ GQ V, ∀ x, f (γ * x) = f x) :
    intC V f = ∫ x in 𝓕, f x ∂μ := by sorry
