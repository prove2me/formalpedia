-- Prove2me | Theorems.hex_bb.hex_b5.Thm_Formalism_L2_Fam_ThC_btopC_eq
-- name    : Formalism.L2.Fam.ThC.btopC_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:13:22.197162+00:00
-- url     : https://prove2.me/theorems/bbb56fee-9bbd-58d2-a66f-7a8e61634e7f
-- title:
--   Th C: btop C eq
-- statement:
--   The Th C construction uses the btop C eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCP.lean#L170-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCP.lean#L170-L180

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

theorem Formalism.L2.Fam.ThC.btopC_eq (G : FormGaps D) (hU : EmbU D) (hR : EmbRat D) (petF : HSp D → ℝ) (A B : HSp D)
    (ι : B.V →ₗ[D.host.E] A.V) (hB : B.SigOK) (hι : HSpace.IsIsomEmb B A ι) (μ : Measure (GA D B)) (𝓕 : Set (GA D B))
    (hp : IsVolPair D B μ 𝓕) (s : GA D B → GA D A) (hs : ∀ h, EmbRel A B ι (s h) h) (φ : afC D A) (F : cuspC D B) :
    btopC petF A B ι φ F = (petCOf D petF (petRC D) B : ℂ) * ∫ h in 𝓕, star (φ.1 (s h)) * F.1.1 h ∂μ := by sorry
