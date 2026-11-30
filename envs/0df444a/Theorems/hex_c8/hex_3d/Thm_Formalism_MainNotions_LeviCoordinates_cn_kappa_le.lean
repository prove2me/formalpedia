-- Prove2me | Theorems.hex_c8.hex_3d.Thm_Formalism_MainNotions_LeviCoordinates_cn_kappa_le
-- name    : Formalism.MainNotions.LeviCoordinates.cn_kappa_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:51:59.081749+00:00
-- url     : https://prove2.me/theorems/c83dffd5-db3b-5204-8b72-ed1b21e403ae
-- title:
--   Levi Coordinates: cn kappa le
-- statement:
--   The Levi Coordinates construction uses the cn kappa le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnOneLtRd.lean#L82-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnOneLtRd.lean#L82-L99

import Definitions.hex_c0.hex_de.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurablePsi
import Definitions.hex_3b.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnOneLtRd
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
open Formalism.HermitianLatticeCounting.S7 (dimN Vsph)

theorem Formalism.MainNotions.LeviCoordinates.cn_kappa_le (Cv Cres : ℝ) (hCv : 1 ≤ Cv) : ∃ n₁ : ℕ, ∀ (X : CData) (S : CSize X) (n₀ : ℕ) (A : ℝ), n₁ ≤ X.I.n →
    X.HypB n₀ A → S.KappaVol Cv → cn_ResBound X Cres → ∀ (J : ℕ) (c : Composition J), 1 ≤ J → J ≤ X.qq →
    S.kap J c ≤ Real.exp (-(1 / 8 * (J : ℝ) * (X.I.n : ℝ) * (X.I.f : ℝ) * Real.log (X.I.n : ℝ))) := by sorry
