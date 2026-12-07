-- Prove2me | Theorems.hex_4d.hex_b9.Thm_GlobalTheory_FlatCM_GramInt_integral_of_coords
-- name    : GlobalTheory.FlatCM.GramInt.integral_of_coords
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:07:46.311743+00:00
-- url     : https://prove2.me/theorems/4db996ad-94d5-587b-ab5f-93209f83f45e
-- title:
--   Gram Int: integral of coords
-- statement:
--   The Gram Int construction uses the integral of coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmHomGramFormIntegralCoordinateLattice.lean#L99-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmHomGramFormIntegralCoordinateLattice.lean#L99-L127

import Mathlib
import Definitions.hex_46.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLinearHomProd
import Definitions.hex_7a.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGramMatricesCmUnitaryShimuraObject
import Definitions.hex_19.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingCompatibleAddFirstSlotComplexStatement
import Definitions.hex_a9.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingCompatibleAddSecondSlotComplexStatement
import Definitions.hex_a1.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingCompatibleScalarSecondSlotConjStatement
import Definitions.hex_62.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalarEqOfWeilPairingEqPrincipalCMTripleStatement
import Definitions.hex_36.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmHomGramFormIntegralCoordinateLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.FlatCM GlobalTheory.FlatCM.GramInt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {K : Type} [Field K] [NumberField K]
  {ρ : 𝓞 K} {σ₁ : K →+* ℂ} {p : ℕ}

theorem GlobalTheory.FlatCM.GramInt.integral_of_coords (X : CMObj H K ρ σ₁ p 0) (gP : Matrix (Fin p) (Fin p) (𝓞 E))
    (gQ : Matrix (Fin 0) (Fin 0) (𝓞 E)) (hG : GlobalTheory.FlatCM.IsGram X gP gQ) (barE : E →+* E)
    (hbar : ∀ x : 𝓞 E, barE x = ((H.bar x : 𝓞 E) : E)) {c d : Fin p → E}
    (hc : c ∈ GlobalTheory.FlatCM.HomLat.coords X) (hd : d ∈ GlobalTheory.FlatCM.HomLat.coords X) :
    ∃ y : 𝓞 E, (y : E) = ∑ a, ∑ b, c a * (gP a b : E) * barE (d b) := by sorry
