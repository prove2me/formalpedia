-- Prove2me | Theorems.hex_70.hex_6c.Thm_GlobalTheory_Ggeo_frobeniusConjugation_conditions_adaptedKernelDatum_alt
-- name    : GlobalTheory.Ggeo.frobeniusConjugation_conditions_adaptedKernelDatum_alt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:59:45.727371+00:00
-- url     : https://prove2.me/theorems/706cc2b8-9362-51a6-a1bb-4b1a8c420585
-- title:
--   Ggeo: frobenius Conjugation conditions adapted Kernel Datum alt
-- statement:
--   The Ggeo construction uses the frobenius Conjugation conditions adapted Kernel Datum alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FrobeniusConjugationConditionsAdaptedKernelDatum.lean#L23-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FrobeniusConjugationConditionsAdaptedKernelDatum.lean#L23-L62

import Mathlib
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_82.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BeData
import Definitions.hex_ee.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsConstantCoeffOne
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_06.hex_6e.Def_Formalism_LocalToGlobal_KernelLattices_AdaptedEnt
import Definitions.hex_dc.hex_5b.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlgT
import Definitions.hex_4a.hex_18.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_OrbitAdmissibleOfSplitBound
import Definitions.hex_a2.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsStandardBasesLatticeAtPlaceOfAdaptedBasesStatement
import Definitions.hex_0b.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AtLinAdaptedCoefEqStandardSeriesStatement
import Definitions.hex_06.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_B0StandardSeriesAdmissibleStatement
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CombOfTied
import Definitions.hex_0e.hex_8c.Def_Development_AutomorphicArithmetic_OrbitLabellings_LatticePairsOddDegreeIsometric
import Definitions.hex_95.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FrobeniusConjugationConditionsAdaptedKernelDatum
import Theorems.hex_c7.hex_6c.Thm_Formalism_BasicNotions_nuRowOK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (F1 F2 OwOK TrDual phFF)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob)
open GlobalTheory GlobalTheory.Ggeo

theorem GlobalTheory.Ggeo.frobeniusConjugation_conditions_adaptedKernelDatum_alt : Formalism.L2.KerInert.AlgTAll → (∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Formalism.L2.Ker.Base D cc δ) (χ : IdE D → ℂ), IsCurveIdeal D cc → IsDiscriminantTwelfthRootOfIdealLattice D cc δ → IsChi D χ → ∀ (p : ℕ) [Fact p.Prime] (lam : Qbar →+* ℂ_[p]), 5 ≤ p → (IsResidueClassZero D p ∨ IsSg D p) → HostAt B χ p lam) → ∀ (D : D7) (L : SizeData₂ D) (hT : GatTies D) (Gi : G.Inst D L) (Gl : G.LatInst D) (K : G.Consts) (Y : DivX D) (cX : ExtraC) (ex : Extra D L hT Gi Gl K Y cX) (t : Formalism.L2.Ker.KerEntTied ex), t.Hyp → t.Adapted → 3 ≤ D.host.splitBound → ∀ ep be sg, OrbitPlaces.EvenConditionsAtC (OrbitPlaces.ofKer (nuRowOK D) t.ent ep be sg) Y := by sorry
