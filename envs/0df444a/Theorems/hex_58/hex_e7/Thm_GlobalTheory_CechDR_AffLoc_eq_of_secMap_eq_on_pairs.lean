-- Prove2me | Theorems.hex_58.hex_e7.Thm_GlobalTheory_CechDR_AffLoc_eq_of_secMap_eq_on_pairs
-- name    : GlobalTheory.CechDR.AffLoc.eq_of_secMap_eq_on_pairs
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T17:01:04.8258+00:00
-- url     : https://prove2.me/theorems/58e777cf-ecdc-4169-8ec6-770519408a46
-- title:
--   Aff Loc: eq of sec Map eq on pairs
-- statement:
--   The Aff Loc construction uses the eq of sec Map eq on pairs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecFunctionsEqOfRestrictionsOnPairs.lean#L10-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecFunctionsEqOfRestrictionsOnPairs.lean#L10-L31

import Mathlib
import Definitions.hex_23.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecPullA
import Definitions.hex_fe.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecFunctionsEqOfRestrictionsOnPairs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CechDR.AffLoc
open GlobalTheory GlobalTheory.CechDR GlobalTheory.CechDR.AffLoc

theorem GlobalTheory.CechDR.AffLoc.eq_of_secMap_eq_on_pairs {X : Scheme.{0}} (B B' : Type) [CommRing B] [CommRing B']
    (x : Sp B ⟶ X) (ψ : Sp B' ⟶ Sp B) (a b : B')
    (h : ∀ (V' : (Sp B').affineOpens) (p : Pair x), V'.1 ≤ ψ ⁻¹ᵁ p.1.1.1 →
      (secMap (𝟙 (Sp B')) V'.1).hom a = (secMap (𝟙 (Sp B')) V'.1).hom b) : a = b := by sorry
