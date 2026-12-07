-- Prove2me | Theorems.hex_b9.hex_2e.Thm_GlobalTheory_GaussLine_smooth_vacuum_line
-- name    : GlobalTheory.GaussLine.smooth_vacuum_line
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:39:18.173387+00:00
-- url     : https://prove2.me/theorems/b92ecc59-df48-5af5-9db6-8620796d9e0d
-- title:
--   Gauss Line: smooth vacuum line
-- statement:
--   The Gauss Line construction uses the smooth vacuum line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilActionOneParamSubgroupGaussVacuumSmooth.lean#L29-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilActionOneParamSubgroupGaussVacuumSmooth.lean#L29-L53

import Mathlib
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
import Definitions.hex_55.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryArchimedeanLineOperatorsOneParameterStatement
import Definitions.hex_f7.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OneParameterOperatorUniqueStatement
import Definitions.hex_5e.hex_75.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OneParameterWeilOperatorDerivativeStatement
import Definitions.hex_6c.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousArchimedeanWeilOperatorLineTripleStatement
import Definitions.hex_a7.hex_61.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsComplexStructureGaussVacuumFockEquationsStatement
import Definitions.hex_c2.hex_73.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaTriplePolynomialFockStableMulTraceLinearStatement
import Definitions.hex_2c.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TracePairingArchimedeanVarsNondegenerateRightStatement
import Definitions.hex_c1.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilOneParamMovesFockVacuumSmoothlyStatement
import Definitions.hex_43.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionOneParamSubgroupGaussVacuumSmooth
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm GlobalTheory.SquareAgree
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Classical
open GlobalTheory GlobalTheory.GaussLine

theorem GlobalTheory.GaussLine.smooth_vacuum_line : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    {a a' : ℕ} (B : Base F E) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W),
    GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.IsTriple B G X om om' → ∀ γ ∈ GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Lines σ G.W, ∀ T : ℝ → SInf F (Fin a × Fin (a + a')) →ₗ[ℂ] SInf F (Fin a × Fin (a + a')),
    (∀ (t : ℝ) (f : SInf F (Fin a × Fin (a + a'))), Acts (evI F) (om (1, γ (Multiplicative.ofAdd t))) f (T t f)) → ∀ f₀, G.M.IsGauss B.ψ B.emb f₀ →
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × (Fin a × Fin (a + a') → mixedEmbedding.mixedSpace F) => T p.1 f₀ p.2) ∧ ∃ f' ∈ G.M.Pol B.ψ B.emb, ∀ x, HasDerivAt (fun t => T t f₀ x) (f' x) 0 := by sorry
