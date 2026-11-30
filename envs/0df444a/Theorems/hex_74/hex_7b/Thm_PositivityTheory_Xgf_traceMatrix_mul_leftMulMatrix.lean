-- Prove2me | Theorems.hex_74.hex_7b.Thm_PositivityTheory_Xgf_traceMatrix_mul_leftMulMatrix
-- name    : PositivityTheory.Xgf.traceMatrix_mul_leftMulMatrix
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:56:42.722724+00:00
-- url     : https://prove2.me/theorems/747ba1a0-06bd-5c48-b301-d9a38f7a1ee2
-- title:
--   Xgf: trace Matrix mul left Mul Matrix
-- statement:
--   The Xgf construction uses the trace Matrix mul left Mul Matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/SqrtDiscriminantBoundsCmField.lean#L33-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/SqrtDiscriminantBoundsCmField.lean#L33-L39

import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_fa.hex_74.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_SqrtDiscriminantBoundsCmField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open PositivityTheory PositivityTheory.Xgf
variable {O J : Type} [CommRing O] [Fintype J] [DecidableEq J]

theorem PositivityTheory.Xgf.traceMatrix_mul_leftMulMatrix (b : Module.Basis J ℤ O) (r : O) (i j : J) :
    (Algebra.traceMatrix ℤ b * Algebra.leftMulMatrix b r) i j = Algebra.trace ℤ O (b i * (r * b j)) := by sorry
