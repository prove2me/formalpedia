-- Prove2me | Theorems.hex_c4.hex_eb.Thm_ModelDimension_Spread_spec_bor
-- name    : ModelDimension.Spread.spec_bor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:54:23.966277+00:00
-- url     : https://prove2.me/theorems/c4ebee4a-5c9e-5e51-9b22-b0ac09497325
-- title:
--   Spread: spec bor
-- statement:
--   The Spread construction uses the spec bor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/TestMem.lean#L16-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/TestMem.lean#L16-L47

import Mathlib
import Definitions.hex_62.hex_e8.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenSpecDesc
import Definitions.hex_40.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FrMapComp
import Definitions.hex_0c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameBorelGroupoidProperties
import Definitions.hex_46.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHold
import Definitions.hex_22.hex_c3.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_TestMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open ModelDimension ModelDimension.Spread
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}

theorem ModelDimension.Spread.spec_bor {Ω : Type} [Field Ω] [Algebra c.F Ω] {S₁ S₂ : Type} [CommRing S₁] [Algebra c.F S₁] [CommRing S₂]
    [Algebra c.F S₂] (φ₁ : S₁ →ₐ[c.F] Ω) (φ₂ : S₂ →ₐ[c.F] Ω) {y₁ : FrPt Xo c S₁} {y₂ : FrPt Xo c S₂}
    {z₁ z₂ : FrPt Xo c Ω} {t : Ix Dw → Ωˣ} (h₁ : FrMap φ₁ y₁ z₁) (h₂ : FrMap φ₂ y₂ z₂) (hb : FrBor t z₁ z₂)
    (A : Subring Ω) (hA₁ : ∀ r, φ₁ r ∈ A) (hA₂ : ∀ r, φ₂ r ∈ A) (hAt : ∀ k, (((t k)⁻¹ : Ωˣ) : Ω) ∈ A)
    {L : Type} [CommRing L] [Algebra c.F L] (ev : A →+* L) (ψ₁ : S₁ →ₐ[c.F] L) (ψ₂ : S₂ →ₐ[c.F] L)
    (e₁ : ∀ r, ψ₁ r = ev ⟨_, hA₁ r⟩) (e₂ : ∀ r, ψ₂ r = ev ⟨_, hA₂ r⟩) {w₁ w₂ : FrPt Xo c L}
    (k₁ : FrMap ψ₁ y₁ w₁) (k₂ : FrMap ψ₂ y₂ w₂) : ∃ t' : Ix Dw → Lˣ, FrBor t' w₁ w₂ := by sorry
