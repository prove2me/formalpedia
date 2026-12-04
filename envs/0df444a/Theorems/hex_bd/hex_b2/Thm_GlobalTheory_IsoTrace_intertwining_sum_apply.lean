-- Prove2me | Theorems.hex_bd.hex_b2.Thm_GlobalTheory_IsoTrace_intertwining_sum_apply
-- name    : GlobalTheory.IsoTrace.intertwining_sum_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:12:55.435021+00:00
-- url     : https://prove2.me/theorems/bdb2ed10-2e7c-5cd7-b880-02ce7a8d1a27
-- title:
--   Iso Trace: intertwining sum apply
-- statement:
--   The Iso Trace construction uses the intertwining sum apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TraceMulEndomorphismIsotypicRep.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TraceMulEndomorphismIsotypicRep.lean#L19-L24

import Mathlib
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_49.hex_45.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ExponentSeparation
import Definitions.hex_a3.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasFiniteRankTraceOfOfRangeLeFiniteDimensionalStatement
import Definitions.hex_82.hex_df.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TraceMatrixPiOperatorStatement
import Definitions.hex_e0.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InjectiveSumOfLinIndepIntertwinersStatement
import Definitions.hex_73.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntertwinerMemISupRangeEqSumSmulStatement
import Definitions.hex_fd.hex_47.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TraceMulEndomorphismIsotypicRep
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
open scoped Classical
open GlobalTheory GlobalTheory.IsoTrace

theorem GlobalTheory.IsoTrace.intertwining_sum_apply {G N X : Type} [Group G] [AddCommGroup N] [Module ℂ N] [AddCommGroup X] [Module ℂ X]
    {π : Representation ℂ G N} {ρ : Representation ℂ G X} {ι : Type} (t : Finset ι)
    (c : ι → ℂ) (φ : ι → π.IntertwiningMap ρ) (n : N) : (∑ j ∈ t, c j • φ j) n = ∑ j ∈ t, c j • φ j n := by sorry
