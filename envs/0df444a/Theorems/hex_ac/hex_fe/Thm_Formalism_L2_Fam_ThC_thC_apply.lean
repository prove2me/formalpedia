-- Prove2me | Theorems.hex_ac.hex_fe.Thm_Formalism_L2_Fam_ThC_thC_apply
-- name    : Formalism.L2.Fam.ThC.thC_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:02:37.702325+00:00
-- url     : https://prove2.me/theorems/acfe9d8a-b808-533e-949d-53a94315a5aa
-- title:
--   Th C: th C apply
-- statement:
--   The Th C construction uses the th C apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCW.lean#L242-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCW.lean#L242-L250

import Definitions.hex_3b.hex_9a.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCOB
import Definitions.hex_ce.hex_ff.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCW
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
variable {ψ : AddChar (AF D.host.F) ℂ}

theorem Formalism.L2.Fam.ThC.thC_apply (G : FormGaps D) (Om : WeilC ψ) (petF : HSp D → ℝ) {V W : HSp D} {χ χ' : chrA D} (h : admitted V W χ χ')
    (hV : V.SigOK) {μ : Measure (GA D V)} {𝓕 : Set (GA D V)} (hp : IsVolPair D V μ 𝓕) (Φ : schC ψ V W) (F : cuspC D V)
    (x : GA D W) : (thC G Om petF V W χ χ' Φ F).1 x =
      (petCOf D petF (petRC D) V : ℂ) * ∫ g in 𝓕, (Om.om V W χ χ' (g, x) Φ).1 0 * F.1.1 g ∂μ := by sorry
