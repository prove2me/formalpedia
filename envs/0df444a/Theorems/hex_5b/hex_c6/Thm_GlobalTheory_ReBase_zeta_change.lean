-- Prove2me | Theorems.hex_5b.hex_c6.Thm_GlobalTheory_ReBase_zeta_change
-- name    : GlobalTheory.ReBase.zeta_change
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:46:57.92862+00:00
-- url     : https://prove2.me/theorems/5bc69273-ff77-5f92-ba50-8052334871ca
-- title:
--   Re Base: zeta change
-- statement:
--   The Re Base construction uses the zeta change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ReBaseZeta.lean#L65-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ReBaseZeta.lean#L65-L78

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_60.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ZetaIdentityPersistsRowColumnChanges
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergOperatorIsotropicTranslationCharSplitStatement
import Definitions.hex_69.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceCharacterAndTranslationCoordsSurjectivStatement
import Definitions.hex_7f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSmulOfCommuteHeisenbergLinearModelSchwartzBruhStatement
import Definitions.hex_4d.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearModelUnitaryConjugate
import Definitions.hex_cd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedFiniteMapsRestriction
import Definitions.hex_c3.hex_39.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ReBaseZeta
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.ReBase
open GlobalTheory.SplitFlip GlobalTheory.SplitWeil
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL Formalism.DoubleCosetMeasures.instBorelGL Formalism.DoubleCosetMeasures.instMeasMat
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [MeasurableSpace k] [BorelSpace k] {A' D : Type} [Fintype A'] [DecidableEq A'] [Fintype D] [DecidableEq D] {a : ℕ}

theorem GlobalTheory.ReBase.zeta_change (μ : Measure (GL (Fin a) k)) [μ.IsHaarMeasure] (μ' : Measure (GL A' k)) [μ'.IsHaarMeasure] (ϖ : kˣ)
    (σ : Fin a ⊕ A' ≃ D) (ν α β : kˣ →* ℂˣ) (hν : ∀ x, α x = ν x * β x) {g : GL (Fin a) k} (hg : g ∈ KO k (Fin a))
    {g' : GL A' k} (hg' : g' ∈ KO k A') {c : GL D k} (hc : c ∈ KO k D) (Φ : Matrix (Fin a) D k → ℂ)
    (Ψ : Matrix A' D k → ℂ) (H : bigP μ ϖ σ ν β Φ = smallP μ' σ ν α Ψ) :
    bigP μ ϖ σ ν β (fun X => ((ν (gdet g * gdet g' * gdet c) : ℂ) • Φ) (g.val * X * c.valᵀ)) =
      smallP μ' σ ν α fun Y => Ψ ((invT g').val * Y * (c⁻¹).val) := by sorry
