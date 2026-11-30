-- Prove2me | Theorems.hex_9c.hex_b5.Thm_GlobalTheory_PeterssonCompare_quotInt_eq
-- name    : GlobalTheory.PeterssonCompare.quotInt_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:01:04.863875+00:00
-- url     : https://prove2.me/theorems/9cb55aed-3067-5f58-afad-74129a884f55
-- title:
--   Petersson Compare: quot Int eq
-- statement:
--   The Petersson Compare construction uses the quot Int eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/IsProbabilityMeasureAutQuotientNormalized.lean#L236-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/IsProbabilityMeasureAutQuotientNormalized.lean#L236-L269

import Mathlib
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_c3.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthonormalFlagTranslateHolds
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_59.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MajLactRmul
import Definitions.hex_a0.hex_d3.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_UnitaryHaarVolume
import Definitions.hex_aa.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsProbabilityMeasureAutQuotientNormalized
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PeterssonCompare
open MeasureTheory NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHaarVolume
open scoped ENNReal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
variable (X : Data E r)

theorem GlobalTheory.PeterssonCompare.quotInt_eq {Λ : Subgroup (RealGrp X)} [Countable Λ]
    (hΛ : ∀ s, s ∈ Λ ↔ ∃ γ ∈ X.Γ, lact γ (baseFr X) = frameOf X s) {𝓕 : Set (RealGrp X)}
    (h𝓕 : IsFundamentalDomain Λ 𝓕 (haarR X)) {F : Frame X.Ψ r → ℝ≥0∞}
    (hF : ∀ γ ∈ X.Γ, ∀ x ∈ X.dom, F (lact γ x) = F x) :
    quotInt X F = ∫⁻ g in 𝓕, F (frameOf X g) ∂(haarR X) := by sorry
