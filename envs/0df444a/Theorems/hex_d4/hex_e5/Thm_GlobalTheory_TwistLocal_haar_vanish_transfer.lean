-- Prove2me | Theorems.hex_d4.hex_e5.Thm_GlobalTheory_TwistLocal_haar_vanish_transfer
-- name    : GlobalTheory.TwistLocal.haar_vanish_transfer
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T16:29:24.423311+00:00
-- url     : https://prove2.me/theorems/d4e50e56-37ac-5d6d-aee5-a56e4a514493
-- title:
--   Twist Local: haar vanish transfer
-- statement:
--   The Twist Local construction uses the haar vanish transfer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeightedOrbitalIntegralTypeTestVanish.lean#L143-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeightedOrbitalIntegralTypeTestVanish.lean#L143-L159

import Mathlib
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_01.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeightedOrbitalIntegralGLZeroOfRadicalIntegralsStatement
import Definitions.hex_2b.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypeFunctionConstantTermVanishSplitPlaceStatement
import Definitions.hex_06.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCyclicOfFiniteQuotient
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Definitions.hex_e5.hex_87.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeightedOrbitalIntegralTypeTestVanish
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
open GlobalTheory.Chamber GlobalTheory.TruncKer GlobalTheory.Cusp
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.TwistLocal

theorem GlobalTheory.TwistLocal.haar_vanish_transfer {G G' : Type} [Group G] [Group G'] [TopologicalSpace G] [TopologicalSpace G']
    [IsTopologicalGroup G] [IsTopologicalGroup G'] [LocallyCompactSpace G'] [SecondCountableTopology G'] [T2Space G']
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace G'] [BorelSpace G'] (e : G ≃ₜ* G') (H : Subgroup G)
    (N : Subgroup G') (hN : IsClosed (N : Set G')) (hHN : ∀ x, e x ∈ N ↔ x ∈ H) (f : G → ℂ) (ν : Measure H)
    [ν.IsHaarMeasure] (h0 : ∀ x y : G, ∫ u : H, f (x * u * y) ∂ν = 0) :
    ∀ (ν' : Measure N) [ν'.IsHaarMeasure] (x y : G'), ∫ u : N, f (e.symm (x * u * y)) ∂ν' = 0 := by sorry
