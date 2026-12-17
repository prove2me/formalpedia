-- Prove2me | Theorems.hex_67.hex_07.Thm_UpperTheory_exists_valuationSubring_below
-- name    : UpperTheory.exists_valuationSubring_below
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:26:09.910247+00:00
-- url     : https://prove2.me/theorems/6707a6c4-f5c5-5e9b-a863-e7fcf57a6906
-- title:
--   Upper Theory: exists valuation Subring below
-- statement:
--   The Upper Theory construction uses the exists valuation Subring below property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsValuationSubringBelow.lean#L68-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsValuationSubringBelow.lean#L68-L99

import Mathlib
import Definitions.hex_ef.hex_f7.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsValuationSubringExtensionP
import Definitions.hex_66.hex_c4.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConsAgree
import Definitions.hex_08.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToIThCapDegOfAddNsmulDivP
import Definitions.hex_3d.hex_84.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ChiLenPicPushforwardOfIsClosedImmersion
import Definitions.hex_59.hex_6c.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsValuationSubringBelow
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

theorem UpperTheory.exists_valuationSubring_below :
    ∀ (p : ℕ) (K L : Type) [Field K] [NumberField K] [Field L] [Countable L] (R : ValuationSubring L) (φ : K →+* R) (V : ValuationSubring K), p.Prime → (p : K) ∈ V.nonunits → ∃ A : ValuationSubring L, A ≤ R ∧ (∀ v ∈ V, (φ v : L) ∈ A) ∧ (p : L) ∈ A.nonunits ∧ ∀ x ∈ R, ∃ m : ℕ, (p : L) ^ m * x ∈ A := by sorry
