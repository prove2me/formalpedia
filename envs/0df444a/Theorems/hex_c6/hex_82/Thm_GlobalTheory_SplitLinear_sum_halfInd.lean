-- Prove2me | Theorems.hex_c6.hex_82.Thm_GlobalTheory_SplitLinear_sum_halfInd
-- name    : GlobalTheory.SplitLinear.sum_halfInd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:39:51.603955+00:00
-- url     : https://prove2.me/theorems/c682d48e-fe31-5926-bc99-989cb73a27fa
-- title:
--   Split Linear: sum half Ind
-- statement:
--   The Split Linear construction uses the sum half Ind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/OmEqSumLattice.lean#L257-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/OmEqSumLattice.lean#L257-L270

import Mathlib
import Definitions.hex_70.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitLinearModelNorm
import Definitions.hex_48.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulCutSubOneEntry
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepThetaDatumHalfEqSmul
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlaceChartOfSplitIdempotent
import Definitions.hex_62.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitSupportedUnitaryComponent
import Definitions.hex_5d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNsmulActO
import Definitions.hex_02.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitChartUniformiserAndResidueCard
import Definitions.hex_19.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RelativeLatticeVolumeOfDetValuation
import Definitions.hex_fb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryGroupCharacterOfHeckeChar
import Definitions.hex_fb.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmEqSumLattice
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitLinear
open GlobalTheory.PlaceModel GlobalTheory.PlaceDatum GlobalTheory.SplitHecke GlobalTheory.ThetaMove MeasureTheory
variable {D : D7} {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ}
variable {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}

theorem GlobalTheory.SplitLinear.sum_halfInd {Λ : AddSubgroup (WO S T)} {a e : AE D} (he : e * e = e) (hc : a * cA D a = 0) (hae : a * e = e)
    (h1 : ∀ u ∈ Λ, e • u ∈ Λ) {g : GA D S} {h : GA D T} (hg : SuppAt e S g) (hh : SuppAt e T h) {R : Finset (WO S T)}
    (hR : ∀ u ∈ R, actO S T g h u ∈ Λ ∧ IsHalf e u)
    (hRu : ∀ w, actO S T g h w ∈ Λ → IsHalf e w → ∃! v, v ∈ R ∧ w - v ∈ Λ)
    (hle : ∀ w ∈ Λ, IsHalf e w → actO S T g h w ∈ Λ) :
    ∑ u ∈ R, (fun t => halfInd a Λ (t + u)) = fun t => halfInd a Λ (actO S T g h t) := by sorry
