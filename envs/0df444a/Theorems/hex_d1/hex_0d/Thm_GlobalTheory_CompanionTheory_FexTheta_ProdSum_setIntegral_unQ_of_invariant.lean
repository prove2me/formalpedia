-- Prove2me | Theorems.hex_d1.hex_0d.Thm_GlobalTheory_CompanionTheory_FexTheta_ProdSum_setIntegral_unQ_of_invariant
-- name    : GlobalTheory.CompanionTheory.FexTheta.ProdSum.setIntegral_unQ_of_invariant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:57:08.925774+00:00
-- url     : https://prove2.me/theorems/d10d616b-6d0b-56be-a682-825e1e6e26cb
-- title:
--   Prod Sum: set Integral un Q of invariant
-- statement:
--   The Prod Sum construction uses the set Integral un Q of invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProductIntegralUnitShift.lean#L49-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProductIntegralUnitShift.lean#L49-L54

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_1b.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitMeasureFiniteCompactSupport
import Definitions.hex_2d.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIntegralUnitShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FexTheta GlobalTheory.CompanionTheory.FexTheta.ProdSum
open GlobalTheory.CompanionTheory.ThetaUnits

theorem GlobalTheory.CompanionTheory.FexTheta.ProdSum.setIntegral_unQ_of_invariant {v : Pl} {F : (Qv v)ˣ → ℂ}
    (h : ∀ x, ∀ e ∈ unQ v, F (x * e) = F x) (a : (Qv v)ˣ) :
    ∫ u in unQ v, F (a * u) ∂multHaar (Qv v) = F a := by sorry
