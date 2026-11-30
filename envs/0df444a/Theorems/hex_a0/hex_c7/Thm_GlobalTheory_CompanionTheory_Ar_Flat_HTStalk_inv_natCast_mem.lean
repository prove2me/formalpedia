-- Prove2me | Theorems.hex_a0.hex_c7.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HTStalk_inv_natCast_mem
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.HTStalk.inv_natCast_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:20:41.321309+00:00
-- url     : https://prove2.me/theorems/a0c70559-d5b4-56d0-8485-75b89eb48cdf
-- title:
--   HTStalk: inv nat Cast mem
-- statement:
--   The HTStalk construction uses the inv nat Cast mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeComponentResidueIntegrality.lean#L91-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeComponentResidueIntegrality.lean#L91-L109

import Mathlib
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_4d.hex_6e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverZpOfInFibre
import Definitions.hex_f9.hex_26.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsExtendLin
import Definitions.hex_5d.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeComponentResidueIntegrality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.Flat ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.HTStalk
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {S : Finset ℕ}
  {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type} {y : (Σ k, J k) → Ω} (𝔐 : HodgeCpt Y S y)

theorem GlobalTheory.CompanionTheory.Ar.Flat.HTStalk.inv_natCast_mem {p : ℕ} (hp : p.Prime) {q : Cpt 𝔐.ξ} (hq : InFibre 𝔐.ξ p q) (b : ℕ) (hb : ¬ p ∣ b) :
    ((b : Ω))⁻¹ ∈ regAt 𝔐.ξ q := by sorry
