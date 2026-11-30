-- Prove2me | Theorems.hex_6d.hex_19.Thm_GlobalTheory_LocNormTau_tauR_inC
-- name    : GlobalTheory.LocNormTau.tauR_inC
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:57:27.907258+00:00
-- url     : https://prove2.me/theorems/6d196547-8692-5c63-89c6-d474b1fe9a27
-- title:
--   Loc Norm Tau: tau R in C
-- statement:
--   The Loc Norm Tau construction uses the tau R in C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommutingUnitsIntegralCofinite.lean#L41-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommutingUnitsIntegralCofinite.lean#L41-L46

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_48.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordL
import Definitions.hex_0e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntCZero
import Definitions.hex_a6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorFixedFieldEmbeddingInjective
import Definitions.hex_7f.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralMonicPolynomialOfUnitRelation
import Definitions.hex_40.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIsIntegralOfIntegralCoordsLocalTensorStatement
import Definitions.hex_6b.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralCoordsScalarTensorInclusionStatement
import Definitions.hex_dd.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutingUnitsIntegralCofinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.AwayOrb GlobalTheory.FinClsLoc
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.LocNormTau
variable {p : ℕ} [Fact p.Prime]
variable (G : HTGroup p) (β : G.Cˣ) (R : Type) [CommRing R] [Algebra ℚ R]

theorem GlobalTheory.LocNormTau.tauR_inC (c : G.C) :
    tauR G β R (inC G R c) = inC G R ((β : G.C) * sh G c * ((β⁻¹ : G.Cˣ) : G.C)) := by sorry
