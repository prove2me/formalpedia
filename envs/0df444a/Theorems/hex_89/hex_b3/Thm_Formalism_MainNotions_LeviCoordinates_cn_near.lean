-- Prove2me | Theorems.hex_89.hex_b3.Thm_Formalism_MainNotions_LeviCoordinates_cn_near
-- name    : Formalism.MainNotions.LeviCoordinates.cn_near
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:29:33.766948+00:00
-- url     : https://prove2.me/theorems/89b3c3c9-729d-4f98-8707-21a3d17be59f
-- title:
--   Levi Coordinates: cn near
-- statement:
--   The Levi Coordinates construction uses the cn near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnTwoPowMul.lean#L68-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnTwoPowMul.lean#L68-L137

import Definitions.hex_3b.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnOneLtRd
import Definitions.hex_f0.hex_b2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CndRefine
import Definitions.hex_c0.hex_f4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnTwoPowMul
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma

theorem Formalism.MainNotions.LeviCoordinates.cn_near : ∃ cb c₂ : ℝ, 0 < cb ∧ 0 < c₂ ∧ ∀ Cv Cres A C₁ : ℝ, 1 ≤ Cv → 1 ≤ A → 1 ≤ C₁ → ∃ n₁ : ℕ,
    ∀ (X : CData) (S : CSize X) (n₀ : ℕ) (C cε : ℝ), n₁ ≤ X.I.n → 1 ≤ n₀ → X.HypC n₀ A C cb → 1 ≤ X.qq → 0 < cε →
    cε ≤ 1 / 90000 → S.Strata → S.Density → S.KappaVol Cv → cn_ResBound X Cres →
    S.NearCount (Formalism.HermitianLatticeCounting.S7.epsN cε X.I.n X.I.f) (3 * Real.sqrt ((X.I.n : ℝ) * Formalism.HermitianLatticeCounting.S7.epsN cε X.I.n X.I.f)) →
    X.NearStep (Formalism.HermitianLatticeCounting.S7.epsN cε X.I.n X.I.f) c₂ 1 (S.Mod C₁) := by sorry
