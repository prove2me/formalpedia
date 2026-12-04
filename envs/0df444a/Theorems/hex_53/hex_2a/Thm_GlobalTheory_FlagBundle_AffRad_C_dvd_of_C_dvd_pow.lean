-- Prove2me | Theorems.hex_53.hex_2a.Thm_GlobalTheory_FlagBundle_AffRad_C_dvd_of_C_dvd_pow
-- name    : GlobalTheory.FlagBundle.AffRad.C_dvd_of_C_dvd_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:22:06.601552+00:00
-- url     : https://prove2.me/theorems/532ac7e6-6929-5c93-8503-0a642b395791
-- title:
--   Aff Rad: C dvd of C dvd pow
-- statement:
--   The Aff Rad construction uses the C dvd of C dvd pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PreservesRadicalPrincipalIdealsOfAffineSpaceCove.lean#L10-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PreservesRadicalPrincipalIdealsOfAffineSpaceCove.lean#L10-L22

import Mathlib
import Definitions.hex_0d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValRSpMapFromSpecStalk
import Definitions.hex_25.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreservesRadicalPrincipalIdealsOfAffineSpaceCove
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier GlobalTheory.FlagBundle
open GlobalTheory GlobalTheory.FlagBundle GlobalTheory.FlagBundle.AffRad

theorem GlobalTheory.FlagBundle.AffRad.C_dvd_of_C_dvd_pow {A σ : Type} [CommRing A] {g : A} (hg : ∀ (x : A) (n : ℕ), g ∣ x ^ n → g ∣ x)
    {P : MvPolynomial σ A} {n : ℕ} (h : MvPolynomial.C g ∣ P ^ n) : MvPolynomial.C g ∣ P := by sorry
