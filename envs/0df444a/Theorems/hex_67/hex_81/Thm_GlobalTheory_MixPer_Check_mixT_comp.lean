-- Prove2me | Theorems.hex_67.hex_81.Thm_GlobalTheory_MixPer_Check_mixT_comp
-- name    : GlobalTheory.MixPer.Check.mixT_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T20:50:15.205605+00:00
-- url     : https://prove2.me/theorems/678124c2-5713-57bb-8c9c-ec06600d427f
-- title:
--   Check: mix T comp
-- statement:
--   The Check construction uses the mix T comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/SymplecticAdjointInclusionZero.lean#L58-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/SymplecticAdjointInclusionZero.lean#L58-L78

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_7d.hex_87.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SymplecticAdjointInclusionZero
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MixPer GlobalTheory.MixPer.Check
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} {S T T₀ : HSp D} {ρ : ℕ} (d : HypDec T T₀ ρ) (n : GA D T) (β : Mx D ρ T₀.rank)
  (y : Mx D S.rank ρ)

theorem GlobalTheory.MixPer.Check.mixT_comp {μ : Measure (Mx D ρ S.rank)} {𝓕 : Set (Mx D ρ S.rank)} (hμ : IsCovolOne (ratMx D ρ S.rank) μ 𝓕)
    {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f)
    (h1 : mt T n⁻¹ ⬝ d.jX = d.jX) (h2 : mt T n⁻¹ ⬝ d.j0 = d.j0 + d.jX ⬝ β) (h3 : d.pY ⬝ mt T n⁻¹ = d.pY) :
    d.mixT S ψ μ 𝓕 (fun w => f (mt T n⁻¹ ⬝ w)) y = jacT ψ d S y n (d.mixT S ψ μ 𝓕 f y) := by sorry
