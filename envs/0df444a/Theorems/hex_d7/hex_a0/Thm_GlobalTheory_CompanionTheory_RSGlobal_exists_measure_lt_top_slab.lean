-- Prove2me | Theorems.hex_d7.hex_a0.Thm_GlobalTheory_CompanionTheory_RSGlobal_exists_measure_lt_top_slab
-- name    : GlobalTheory.CompanionTheory.RSGlobal.exists_measure_lt_top_slab
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:13:07.180865+00:00
-- url     : https://prove2.me/theorems/d7a02d53-a005-50ba-901f-732fb5317abe
-- title:
--   RSGlobal: exists measure lt top slab
-- statement:
--   The RSGlobal construction uses the exists measure lt top slab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FundamentalDomainInvarianceOfDescription.lean#L34-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FundamentalDomainInvarianceOfDescription.lean#L34-L72

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_3b.hex_e4.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Unimodular
import Definitions.hex_01.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainInvarianceOfDescription
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology Set
open GroundTheory.Global GroundTheory.Global.IdeleGroup GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open scoped NumberField.AdeleRing ENNReal Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSGlobal
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GlobalTheory.CompanionTheory.RSGlobal.exists_measure_lt_top_slab (μ : Measure (AdelicGLn.AdelicGL K n)) [μ.IsHaarMeasure] :
    ∃ E : Set (AdelicGLn.AdelicGL K n), μ E < ⊤ ∧ ∀ g : AdelicGLn.AdelicGL K n,
      1 ≤ (ideleModule K (AdelicGLn.det K n g) : ℝ) → (ideleModule K (AdelicGLn.det K n g) : ℝ) ≤ Real.exp 1 →
        ∃ γ : GL (Fin n) K, AdelicGLn.diagonal K n γ * g ∈ E := by sorry
