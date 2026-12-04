-- Prove2me | Theorems.hex_5f.hex_da.Thm_GlobalTheory_TwistLocal_exists_conj_diag_of_idem
-- name    : GlobalTheory.TwistLocal.exists_conj_diag_of_idem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T16:29:24.854901+00:00
-- url     : https://prove2.me/theorems/5fdaca15-c1b8-5f89-ab48-961f5ddb3457
-- title:
--   Twist Local: exists conj diag of idem
-- statement:
--   The Twist Local construction uses the exists conj diag of idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeightedOrbitalIntegralTypeTestVanish.lean#L44-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeightedOrbitalIntegralTypeTestVanish.lean#L44-L93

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

theorem GlobalTheory.TwistLocal.exists_conj_diag_of_idem (k : Type) [Field k] (r : ℕ) (ε : Matrix (Fin r) (Fin r) k) (hε : ε * ε = ε) :
    ∃ g : GL (Fin r) k, ε * (g : Matrix (Fin r) (Fin r) k) =
      (g : Matrix (Fin r) (Fin r) k) * Matrix.diagonal (fun i : Fin r => if i.val < ε.rank then (1 : k) else 0) := by sorry
