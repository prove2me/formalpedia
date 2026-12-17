-- Prove2me | Theorems.hex_75.hex_14.Thm_SheetDecomposition_mu_flag_side
-- name    : SheetDecomposition.mu_flag_side
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:12:14.331178+00:00
-- url     : https://prove2.me/theorems/7514fd83-4911-5dec-b184-44d4b1f2a5c0
-- title:
--   Sheet Decomposition: mu flag side
-- statement:
--   The Sheet Decomposition construction uses the mu flag side property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushMuLink.lean#L62-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushMuLink.lean#L62-L86

import Definitions.hex_d4.hex_2d.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushMuLinkA
import Definitions.hex_69.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DetLatticeFlagTensorStatement
import Definitions.hex_09.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionDatumDegreeSumStatement
import Definitions.hex_70.hex_ed.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushMuLink
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Tor.Level H} {Xo : Moduli D l}
  {c : Coeff l} {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {S' : Finset ℕ} {Ω' : Type} [Field Ω'] {K' : Type} [Fintype K']
  {J' : K' → Type} [∀ k, Fintype (J' k)] {y' : (Σ k, J' k) → Ω'} {𝔐' : HodgeCpt Y S' y'} (Fl : 𝔐'.Flag)

theorem SheetDecomposition.mu_flag_side (hC : ChartVal) {x : CMType H × Fin (D.p + D.q) → K' → ℤ} {e : CMType H × Fin (D.p + D.q) → Ω'}
    (hR : Fl.RootLines x e) (hb : ∀ s, LinearIndependent Ω' (Fl.b s)) {Ω₃ : Type} [Field Ω₃] {O : ValuationSubring Ω₃}
    {i : Ω' →+* Ω₃} {q : Cpt 𝔐'.ξ} (hD : Dom O i 𝔐'.ξ q) {t : CMType H → Ω'}
    (ht : ∀ τ, (detLat (𝔐'.V (.inr τ)) (Fl.b (.inr τ))).IsGenAt q (t τ)) :
    vdeg O (fun a => i (y' a)) (muDeg x) * O.valuation (i (∏ τ, ∏ m, e (τ, muRev D.p D.q m))) * O.valuation (i (∏ τ, t τ)) = 1 := by sorry
