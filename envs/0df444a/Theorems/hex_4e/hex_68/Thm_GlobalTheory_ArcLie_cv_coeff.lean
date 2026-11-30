-- Prove2me | Theorems.hex_4e.hex_68.Thm_GlobalTheory_ArcLie_cv_coeff
-- name    : GlobalTheory.ArcLie.cv_coeff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:23:29.192979+00:00
-- url     : https://prove2.me/theorems/4e68b06f-9a6c-5958-8a91-be52571a88ad
-- title:
--   Arc Lie: cv coeff
-- statement:
--   The Arc Lie construction uses the cv coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/FrameMatrixHasSum.lean#L77-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/FrameMatrixHasSum.lean#L77-L128

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ca.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfForallExistsLsumETwoPi
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_9a.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DerivativeAlongTangentCombinationModuli
import Definitions.hex_33.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDerivAt0OfIsPullback
import Definitions.hex_90.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FrameMatrixHasSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcLie
open Filter GlobalTheory.Conv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped LaurentSeries
variable {Ω : Type} (p : Ω → ℂ)
variable {p}

theorem GlobalTheory.ArcLie.cv_coeff {F : Type} {m : ℕ} {A : F → Fin m → ℂ⸨X⸩} {B : F → ℂ⸨X⸩} {G : Fin m → ℂ⸨X⸩}
    {Aw : F → Fin m → Ω → ℂ} {Bw : F → Ω → ℂ} {Gw : Fin m → Ω → ℂ}
    (hB : ∀ f, B f = ∑ k, G k * A f k) (hsep : ∀ a : Fin m → ℂ⸨X⸩, (∀ f, ∑ k, a k * A f k = 0) → a = 0)
    (cA : ∀ f k, Cv p (A f k) (Aw f k)) (cB : ∀ f, Cv p (B f) (Bw f))
    (hw : ∀ f, ∀ᶠ ω in high p, Bw f ω = ∑ k, Gw k ω * Aw f k ω) (k : Fin m) : Cv p (G k) (Gw k) := by sorry
