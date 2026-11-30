-- Prove2me | Theorems.hex_b4.hex_6f.Thm_GlobalTheory_MixModel_Check_mixedModelTarget_heisenberg_anisotropic_part
-- name    : GlobalTheory.MixModel.Check.mixedModelTarget_heisenberg_anisotropic_part
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:28:01.420403+00:00
-- url     : https://prove2.me/theorems/b46fd088-2118-594b-8caf-0b881e3e80e5
-- title:
--   Check: mixed Model Target heisenberg anisotropic part
-- statement:
--   The Check construction uses the mixed Model Target heisenberg anisotropic part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/MixedModelTargetHeisenbergAnisotropicPart.lean#L113-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/MixedModelTargetHeisenbergAnisotropicPart.lean#L113-L119

import Mathlib
import Definitions.hex_c1.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompSymplInclIsotropicInclAnisotropic
import Definitions.hex_20.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_MixedModelTargetHeisenbergAnisotropicPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MixModel GlobalTheory.MixModel.Check
open GlobalTheory.OrientedHeis HypDec
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
variable {S T T₀ : HSp D} {ρ : ℕ} (d : HypDec T T₀ ρ) (μ : Measure (Mx D ρ S.rank)) (𝓕 : Set (Mx D ρ S.rank))

theorem GlobalTheory.MixModel.Check.mixedModelTarget_heisenberg_anisotropic_part (f : WO S T → ℂ) (u : WO S T₀) (y : Mx D S.rank ρ) :
    d.mixT S ψ μ 𝓕 (heisO ψ S T (d.inc0 S u) f) y = heisO ψ S T₀ u (d.mixT S ψ μ 𝓕 f y) := by sorry
