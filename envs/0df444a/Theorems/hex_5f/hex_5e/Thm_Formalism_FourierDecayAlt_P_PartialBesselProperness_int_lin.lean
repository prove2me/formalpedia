-- Prove2me | Theorems.hex_5f.hex_5e.Thm_Formalism_FourierDecayAlt_P_PartialBesselProperness_int_lin
-- name    : Formalism.FourierDecayAlt.P.PartialBesselProperness.int_lin
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:55:31.022018+00:00
-- url     : https://prove2.me/theorems/5f5e8dd3-ac49-57e0-b0b6-2422d1a76dfa
-- title:
--   Partial Bessel Properness: int lin
-- statement:
--   The Partial Bessel Properness construction uses the int lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RdVZeroOfVanish.lean#L348-L359
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RdVZeroOfVanish.lean#L348-L359

import Definitions.hex_44.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbWords
import Definitions.hex_4a.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftFubiniNormalizedTower
import Definitions.hex_af.hex_15.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RdVZeroOfVanish
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PartialBesselProperness
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k p ρ n : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
open Formalism.FourierDecayAlt.P.CapelliWordSumExpansion

theorem Formalism.FourierDecayAlt.P.PartialBesselProperness.int_lin {α : Type*} [MeasurableSpace α] {μ : Measure α} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [CompleteSpace V] (P : Prop) [Decidable P] (u : ℂ) {f0 fA fB : α → V}
    (h0 : Integrable f0 μ) (hA : Integrable fA μ) (hB : Integrable fB μ) :
    ∫ x, ((if P then u • f0 x else 0) + (fA x + Complex.I • fB x)) ∂μ =
      (if P then u • ∫ x, f0 x ∂μ else 0) + (∫ x, fA x ∂μ + Complex.I • ∫ x, fB x ∂μ) := by sorry
