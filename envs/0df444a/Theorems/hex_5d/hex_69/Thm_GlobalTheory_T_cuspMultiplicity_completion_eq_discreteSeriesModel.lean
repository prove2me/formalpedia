-- Prove2me | Theorems.hex_5d.hex_69.Thm_GlobalTheory_T_cuspMultiplicity_completion_eq_discreteSeriesModel
-- name    : GlobalTheory.T.cuspMultiplicity_completion_eq_discreteSeriesModel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:41:58.285754+00:00
-- url     : https://prove2.me/theorems/5d69707e-dd06-567c-9b82-9a5db7e24cf3
-- title:
--   T: cusp Multiplicity completion eq discrete Series Model
-- statement:
--   The T construction uses the cusp Multiplicity completion eq discrete Series Model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CuspMultiplicityCompletionEqDiscreteSeriesModelStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CuspMultiplicityCompletionEqDiscreteSeriesModelStatement.lean#L13-L14

import Mathlib
import Definitions.hex_ce.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspMultiplicityCompletionEqDiscreteSeriesModel
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PseudoCoefficientUpqTrivial
import Definitions.hex_2a.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspMultiplicityCompletionEqDiscreteSeriesModelStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cuspMultiplicity_completion_eq_discreteSeriesModel : ∀ (D : D7) (V : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S) (μ : Measure (GA D V)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (π : GA D V →* (H →L[ℂ] H)), IsIrrUnitary π → ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ (GfC V) W), σ.IsIrreducible → IsAdmissible σ → IsCopyFinDS σ M π ⊤ → mCusp V μ π = mCuspDS μ σ M := by sorry
