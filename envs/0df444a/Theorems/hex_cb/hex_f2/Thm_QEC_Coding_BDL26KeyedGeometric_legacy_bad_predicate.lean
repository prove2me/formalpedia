-- Prove2me | Theorems.hex_cb.hex_f2.Thm_QEC_Coding_BDL26KeyedGeometric_legacy_bad_predicate
-- name    : QEC.Coding.BDL26KeyedGeometric.legacy_bad_predicate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T08:54:21.025178+00:00
-- url     : https://prove2.me/theorems/cbf227d3-3194-48e4-907e-34cd8b09244e
-- title:
--   BDL26 Keyed Geometric: legacy bad predicate
-- statement:
--   Exact union of ALL grid centers and intersection of ALL triangles/coordinates.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/KeyedGeometricLegacy.lean#L71-L75
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/KeyedGeometricLegacy.lean#L71-L75

import Definitions.hex_08.hex_f3.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_KeyedGeometricAvoidance
import Definitions.hex_d2.hex_66.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_KeyedGeometricLegacy
import Theorems.hex_1c.hex_0c.Thm_QEC_Coding_BDL26RandomPerturbation_triangleKey_injective

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26KeyedGeometric
open BDL26FiniteTannerSquare BDL26BoundedValence BDL26ReplacementEmbedding
open BDL26RandomPerturbation
open QEC.Coding.ProbabilisticConstruction
open QEC.Coding.ProbabilisticConstruction.SphericalCap
open MeasureTheory

theorem QEC.Coding.BDL26KeyedGeometric.legacy_bad_predicate (P : TannerSquarePresentation) (J : Vertex P → Space)
    (r l : ℝ) (K : ℕ) (e : KeyEvent P (triangleKey P) (triangleKey_injective P) J r) :
    (legacyAssignmentEquiv P J r e) ⁻¹'
      eventBad P J r l K (legacyEventEquiv P J r e) =
      keyBad P (triangleKey P) (triangleKey_injective P) J r l K e := by sorry
