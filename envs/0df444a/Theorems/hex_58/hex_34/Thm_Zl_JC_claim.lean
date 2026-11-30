-- Prove2me | Theorems.hex_58.hex_34.Thm_Zl_JC_claim
-- name    : Zl.JC.claim
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:15:08.019764+00:00
-- url     : https://prove2.me/theorems/58349837-e90b-5652-abb7-679c5a9589d9
-- title:
--   JC: claim
-- statement:
--   The JC construction uses the claim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/SquareIntegrableTempered/CasselmanCriterion/Development.lean#L36-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/SquareIntegrableTempered/CasselmanCriterion/Development.lean#L36-L109

import Mathlib
import Definitions.hex_62.hex_8c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanCriterion_Zj
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Definitions.hex_7a.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NotMemLpOfGrowthStatement
import Definitions.hex_03.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LtOneOfPowerBoundStatement
import Definitions.hex_69.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeOneOfPowerBoundsStatement
import Definitions.hex_3b.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantFunctionalOpenStabilizerStatement
import Definitions.hex_73.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationLtOneOfPowTendstoZeroStatement
import Definitions.hex_96.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothRepIsSmoothFoundationStatement
import Definitions.hex_58.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockIndexMonotoneStatement
import Definitions.hex_24.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviEmbeddingMemLeviStatement
import Definitions.hex_ba.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockCentralElementCommutesLeviStatement
import Definitions.hex_a8.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractingCentralUnipotentCongruenceStatement
import Definitions.hex_8e.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetModuleEquivFoundationStatement
import Definitions.hex_e4.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubquotientScalarActionModStatement
import Definitions.hex_10.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubquotientNontrivialExistsMemStatement
import Definitions.hex_0f.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PiTensorCentralBlockScalarStatement
import Definitions.hex_af.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityNeZeroSubquotientStatement
import Definitions.hex_f1.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PiTensorIrreducibleNontrivialStatement
import Definitions.hex_72.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleCentralLeviFixedSubmoduleStatement
import Definitions.hex_60.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleCentralLeviCongruenceStatement
import Definitions.hex_5e.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LpCoefficientCenterNormPreservedStatement
import Definitions.hex_dc.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LastBlockCentralScalarModulusOneStatement
import Definitions.hex_62.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusContractingBlockLtOneStatement
import Definitions.hex_bd.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractingDoubleCosetMeasurableStatement
import Definitions.hex_b7.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractingDoubleCosetVolumeBoundStatement
import Definitions.hex_33.hex_6d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanCriterion_Development
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult MeasureTheory
open Zl Zl.JC
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem Zl.JC.claim {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V)
    (hs : IsSmooth π) (hi : π.IsIrreducible) {h : ℕ} (x : Fin h → IrrGL k) (hd : ∑ a, (x a).1 = N)
    (hjm : Zc.jm x hd π ≠ 0) (t : kˣ) (hv : ValuativeRel.valuation k (t : k) < 1) (c : Fin h → ℂ)
    (hc : ∀ i, Zl.ScalarBy (x i) t (c i)) (j : Fin h) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ (w : V) (l : Module.Dual ℂ V),
      (∀ g ∈ GroundTheory.Automorphic.GLnLocal.congruenceSubgroup k N m, π g w = w) ∧
      (∀ g ∈ GroundTheory.Automorphic.GLnLocal.congruenceSubgroup k N m, l ∘ₗ π g = l) ∧
      ∀ r : ℕ, l (π ((leviEmb k (stdBlocks (fun a => (x a).1) hd) (zj (fun a => (x a).1) t j)) ^ r) w) =
        ((((deltaHalf k (fun a => Fin ((x a).1)) (zj (fun a => (x a).1) t j) : ℂˣ) : ℂ)) *
          ∏ i ∈ Finset.univ.filter (· ≤ j), c i) ^ r := by sorry
