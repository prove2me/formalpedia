-- Prove2me | Theorems.hex_b5.hex_d9.Thm_UpperTheory_exists_valuationSubring_extension_p
-- name    : UpperTheory.exists_valuationSubring_extension_p
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:29:16.47998+00:00
-- url     : https://prove2.me/theorems/b5d90921-c28e-5f98-9a0f-e1cf607da2cb
-- title:
--   Upper Theory: exists valuation Subring extension p
-- statement:
--   The Upper Theory construction uses the exists valuation Subring extension p property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsValuationSubringExtensionP.lean#L87-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsValuationSubringExtensionP.lean#L87-L187

import Mathlib
import Definitions.hex_66.hex_c4.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConsAgree
import Definitions.hex_08.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToIThCapDegOfAddNsmulDivP
import Definitions.hex_3d.hex_84.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ChiLenPicPushforwardOfIsClosedImmersion
import Definitions.hex_ef.hex_f7.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsValuationSubringExtensionP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.ConsGeo

theorem UpperTheory.exists_valuationSubring_extension_p :
    ∀ (p : ℕ) (K κ : Type) [Field K] [NumberField K] [Field κ] [Countable κ] (φ : K →+* κ) (V : ValuationSubring K), p.Prime → (p : K) ∈ V.nonunits → ∃ A : ValuationSubring κ, (∀ v ∈ V, φ v ∈ A) ∧ (p : κ) ∈ A.nonunits ∧ ∀ x : κ, ∃ m : ℕ, (p : κ) ^ m * x ∈ A := by sorry
