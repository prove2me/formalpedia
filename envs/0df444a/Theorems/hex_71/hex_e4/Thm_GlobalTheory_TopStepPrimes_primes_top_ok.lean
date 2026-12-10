-- Prove2me | Theorems.hex_71.hex_e4.Thm_GlobalTheory_TopStepPrimes_primes_top_ok
-- name    : GlobalTheory.TopStepPrimes.primes_top_ok
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T19:34:07.082829+00:00
-- url     : https://prove2.me/theorems/71e44c3e-2fc4-5356-bbe9-bf3e5a70577e
-- title:
--   Top Step Primes: primes top ok
-- statement:
--   The Top Step Primes construction uses the primes top ok property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RedGLEqOneOfLqPrinc.lean#L71-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RedGLEqOneOfLqPrinc.lean#L71-L92

import Mathlib
import Definitions.hex_b7.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StepZeroTwistReferenceTupleEqId
import Definitions.hex_bc.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsClosedNFlag
import Definitions.hex_ca.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryUnimodularExistsFundamentalDomain
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_42.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IntegralFundamentalDomainEqSumDoubleCoset
import Definitions.hex_9c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantHaarAdelicUnitaryGroupHermiti
import Definitions.hex_ba.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFramedChartFromAdelicDictionary
import Definitions.hex_ff.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemFramedLevelIffTwoAdelicPoints
import Definitions.hex_0a.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DecoratedPointClassesBijectiveDoubleCosets
import Definitions.hex_de.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StabIffMemConj
import Definitions.hex_90.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsK1PointCongruent
import Definitions.hex_db.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RedGLEqOneOfLqPrinc
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.TopStep Matrix
open Formalism.L2.Theta GlobalTheory.Mem.Th Filter Topology MeasureTheory
open GlobalTheory.Mem.ColAd GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2.TC
open Formalism.MainNotions Formalism.L2.Ker Formalism.UG GlobalTheory.Mem.Col2.TopCh
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory.TopStepPrimes

theorem GlobalTheory.TopStepPrimes.primes_top_ok : ∀ {B : Base} {X : PreX B.toPre} {I : TC B X}, I.Ok → ∀ (u : B.Word) (a : I.ι), Disjoint (B.primes X).vGs (I.Q a) ∧ (∀ P ∈ uSG ∅ (uSG (B.primes X).vGs (I.Q a)), conjPrime₂ P ∉ uSG ∅ (uSG (B.primes X).vGs (I.Q a))) ∧ ∀ (P : I.Q a) (g : ↥(GLint B.fields.E (B.R.N B.R.m - 1) P.1)), lqPrinc P.1 1 (g : Sp B.fields.E (B.R.N B.R.m - 1) ≃ₗ[B.fields.E] Sp B.fields.E (B.R.N B.R.m - 1)) → ∃ h : g ∈ (levQX B.R I.sel (I.tup a) P).H, (levQX B.R I.sel (I.tup a) P).lam ⟨g, h⟩ = 1 := by sorry
