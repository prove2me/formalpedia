-- Prove2me | Theorems.hex_c7.hex_6b.Thm_GlobalTheory_LinearModelL2_ip_cosets
-- name    : GlobalTheory.LinearModelL2.ip_cosets
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:08:17.807007+00:00
-- url     : https://prove2.me/theorems/c76b61ae-89df-597f-8d88-72933a39b863
-- title:
--   Linear Model L2: ip cosets
-- statement:
--   The Linear Model L2 construction uses the ip cosets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleLinearWittModelNonvanishing.lean#L171-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleLinearWittModelNonvanishing.lean#L171-L213

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_75.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearWeilFunctionalUnramifiedVector
import Definitions.hex_3d.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSmulOfCommuteHeisenbergLinearModelSchwartzBruh
import Definitions.hex_65.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerOperatorHeisenbergInnerPreserving
import Definitions.hex_e5.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenSubgroupPeriodicStatement
import Definitions.hex_e5.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinsetEqSumAddCosetIndicatorStatement
import Definitions.hex_c1.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterTrivialMatrixLatticeOpenCompactBasisStatement
import Definitions.hex_ac.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerPreservesSchwartzBruhat
import Definitions.hex_18.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleLinearWittModelNonvanishing
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun MeasureTheory Topology
open scoped Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.LinearModelL2
open GlobalTheory.LinSchur
open Classical

theorem GlobalTheory.LinearModelL2.ip_cosets {T : Type} [TopologicalSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
    {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n d : ℕ}
    (μ : Measure T) (ψ0 : AddChar k ℂ) (hψ : Continuous ψ0)
    (ι : (T → ℂ) →ₗ[ℂ] (Matrix (Fin n) (Fin d) k → ℂ)) (hinj : Set.InjOn ι (SB T))
    (Tr : Matrix (Fin n) (Fin d) k → (T → ℂ) → T → ℂ) (Mu : (Matrix (Fin n) (Fin d) k →ₗ[k] k) → (T → ℂ) → T → ℂ)
    (hTr : ∀ C, ∀ φ ∈ SB T, Tr C φ ∈ SB T ∧ ι (Tr C φ) = fun Y => ι φ (Y + C))
    (hMu : ∀ l, ∀ φ ∈ SB T, Mu l φ ∈ SB T ∧ ι (Mu l φ) = fun Y => ψ0 (l Y) * ι φ Y)
    (hTrI : ∀ C φ φ', ip μ (Tr C φ) (Tr C φ') = ip μ φ φ')
    (hMuI : ∀ l φ φ', ip μ (Mu l φ) (Mu l φ') = ip μ φ φ')
    (s : k) (x0 : T → ℂ) (hx0 : x0 ∈ SB T) (hιx0 : ι x0 = cind (latt ψ0 n d s) 0)
    (y y' : Matrix (Fin n) (Fin d) k) :
    ip μ (Tr (-y) x0) (Tr (-y') x0) = if y - y' ∈ latt ψ0 n d s then ip μ x0 x0 else 0 := by sorry
