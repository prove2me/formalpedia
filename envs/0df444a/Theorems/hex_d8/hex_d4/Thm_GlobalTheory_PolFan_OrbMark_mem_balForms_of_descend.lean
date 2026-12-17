-- Prove2me | Theorems.hex_d8.hex_d4.Thm_GlobalTheory_PolFan_OrbMark_mem_balForms_of_descend
-- name    : GlobalTheory.PolFan.OrbMark.mem_balForms_of_descend
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:19:48.246439+00:00
-- url     : https://prove2.me/theorems/d8d442e4-0cb7-585f-a198-a6bcd66f12cd
-- title:
--   Orb Mark: mem bal Forms of descend
-- statement:
--   The Orb Mark construction uses the mem bal Forms of descend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CellRayInConeOfMarkedFormPieces.lean#L43-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CellRayInConeOfMarkedFormPieces.lean#L43-L54

import Mathlib
import Definitions.hex_3e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfIsOrbFormConst
import Definitions.hex_2a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullAddInjective
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingOfIntegersAutCommHostConjugationStatement
import Definitions.hex_21.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntBilinFormDescendAlongSurjectiveStatement
import Definitions.hex_ed.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvalPullSemilinearOfIsTwInv
import Definitions.hex_c9.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeCellOfLinearPieceThroughCellPointStatement
import Definitions.hex_eb.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfToRealRel
import Definitions.hex_e4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdCone
import Definitions.hex_eb.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellRayInConeOfMarkedFormPieces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolFan.OrbMark
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.OrbMark

theorem GlobalTheory.PolFan.OrbMark.mem_balForms_of_descend {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) {X Y : Type} [AddCommGroup X]
    [Module (𝓞 E) X] [AddCommGroup Y] [Module (𝓞 E) Y] (τ : 𝓞 E ≃+* 𝓞 E) {f : X →+ Y} (hf : Function.Surjective f)
    (hsm : ∀ (a : 𝓞 E) (x : X), f (a • x) = τ a • f x) {δ : LinearMap.BilinForm ℤ X} (hδ : δ ∈ balForms H.bar X)
    {ε : LinearMap.BilinForm ℤ Y} (hε : ∀ x y, ε (f x) (f y) = δ x y) : ε ∈ balForms H.bar Y := by sorry
