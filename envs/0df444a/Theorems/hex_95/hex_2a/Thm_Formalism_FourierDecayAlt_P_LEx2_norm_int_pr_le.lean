-- Prove2me | Theorems.hex_95.hex_2a.Thm_Formalism_FourierDecayAlt_P_LEx2_norm_int_pr_le
-- name    : Formalism.FourierDecayAlt.P.LEx2.norm_int_pr_le
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T01:53:40.747548+00:00
-- url     : https://prove2.me/theorems/952ad19c-3c8c-42dc-9ce1-806c5396c509
-- title:
--   LEx2: norm int pr le
-- statement:
--   The LEx2 construction uses the norm int pr le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ThetaLimit.lean#L546-L551
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ThetaLimit.lean#L546-L551

import Definitions.hex_cf.hex_73.Def_Formalism_HermitianCurvature_StatementLE
import Definitions.hex_11.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThetaLimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LEx2
open Formalism.FourierDecayAlt.LE
open MeasureTheory Filter Topology Finset
open scoped ComplexConjugate

theorem Formalism.FourierDecayAlt.P.LEx2.norm_int_pr_le (B : Base) {A : Type} [Fintype A] (wt : B.Ω → A → ℝ) (hpos : ∀ ω a, 0 ≤ wt ω a) (a b : Fn B A)
    (ha : Integrable (LE.sq B wt a) B.μ) (hb : Integrable (LE.sq B wt b) B.μ) (δ : ℝ) (hδ : 0 < δ) :
    ‖∫ ω, pr B wt a b ω ∂B.μ‖ ≤ ((∫ ω, LE.sq B wt a ω ∂B.μ) / δ + δ * ∫ ω, LE.sq B wt b ω ∂B.μ) / 2 := by sorry
