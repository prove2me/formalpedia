-- Prove2me | Theorems.hex_86.hex_ad.Thm_GlobalTheory_ShFam_GalCarry_induced_of_adlIso
-- name    : GlobalTheory.ShFam.GalCarry.induced_of_adlIso
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:49:42.76598+00:00
-- url     : https://prove2.me/theorems/86adf2e4-e12f-5235-b563-ca72f364995b
-- title:
--   Gal Carry: induced of adl Iso
-- statement:
--   The Gal Carry construction uses the induced of adl Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithTopOfAdelicIso.lean#L108-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithTopOfAdelicIso.lean#L108-L203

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
variable {C : CxSt F}

theorem GlobalTheory.ShFam.GalCarry.induced_of_adlIso {A : Adl C Y} {A' : Adl C Y'} {φ : Y.X ≅ Y'.X} {ψ : Y'.Fn →+* Y.Fn} {u : Y.Fnˣ}
    (h : AdlIso A A' φ ψ u) {M' : Model Y'} {L : HermLB M'.p} {k : ℕ+} {cf : HeightOneSpectrum (𝓞 F) → ℝ}
    (hI : A'.Induced M' L k cf) : A.Induced (modelOfIso M' φ h.1.1 h.1.2.2.1) L k cf := by sorry
