-- Prove2me | Theorems.hex_7b.hex_5e.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegZ_vmap_rel
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.DegZ.vmap_rel
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:18:10.746388+00:00
-- url     : https://prove2.me/theorems/7b5ec916-f7bf-563b-8f9a-f1812553d630
-- title:
--   Deg Z: vmap rel
-- statement:
--   The Deg Z construction uses the vmap rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsSubMemEigW.lean#L171-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsSubMemEigW.lean#L171-L179

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_38.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsSubMemEigW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.DegZ
variable {E : Type} [Field E] [NumberField E] [StarRing (𝓞 E)]

theorem GlobalTheory.CompanionTheory.Ar.Flat.DegZ.vmap_rel {R R' K L : Type} [CommRing R] [CommRing R'] [CommRing K] [CommRing L] {d r : ℕ} (v₀ : R →+* K)
    (v : R' →+* L) (j : L →+* K) (c : R' →+* R) (h : j.comp v = v₀.comp c) (φ' ψ' : Germ.Pt R 1 d)
    (lam' : Germ.PS R 2 d) (x' : (Fin d → R') × (Fin d → R')) (m : Fin r → R)
    (x : Fin r → (Fin d → R) × (Fin d → R)) :
    vmap v₀ (transH φ' ψ' lam' (vmap c x') - ∑ l, m l • x l) =
      transH (fun i => MvPowerSeries.map v₀ (φ' i)) (fun i => MvPowerSeries.map v₀ (ψ' i))
        (MvPowerSeries.map v₀ lam') (vmap j (vmap v x')) - ∑ l, v₀ (m l) • vmap v₀ (x l) := by sorry
