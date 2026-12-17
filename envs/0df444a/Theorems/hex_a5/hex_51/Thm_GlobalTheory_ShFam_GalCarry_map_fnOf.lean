-- Prove2me | Theorems.hex_a5.hex_51.Thm_GlobalTheory_ShFam_GalCarry_map_fnOf
-- name    : GlobalTheory.ShFam.GalCarry.map_fnOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:53:36.940253+00:00
-- url     : https://prove2.me/theorems/a551267b-474a-57ed-991d-c927bb3ae684
-- title:
--   Gal Carry: map fn Of
-- statement:
--   The Gal Carry construction uses the map fn Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithTopOfAdelicIso.lean#L44-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithTopOfAdelicIso.lean#L44-L52

import Mathlib
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_88.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricPullback
import Definitions.hex_d9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithTopOfAdelicIso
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
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.GalCarry
open GlobalTheory.TrueGeo ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.TrueGeo.InducedPull
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.GalCarry
variable {F : Type} [Field F] [NumberField F] {Y Y' : Var F}
omit [NumberField F]

theorem GlobalTheory.ShFam.GalCarry.map_fnOf {f : Y.X ⟶ Y'.X} {ψ : Y'.Fn →+* Y.Fn} (hg : genericPt Y ≫ f = spMap ψ ≫ genericPt Y')
    {U' : Y'.X.Opens} {U : Y.X.Opens} (l : U ≤ f ⁻¹ᵁ U') (h : genericPoint Y.X ∈ U)
    (h' : genericPoint Y'.X ∈ U') (a : Γ(Y'.X, U')) :
    ψ (fnOf U' h' a) = fnOf U h ((f.appLE U' U l).hom a) := by sorry
