-- Prove2me | Theorems.hex_4f.hex_61.Thm_GlobalTheory_T_adelic_metric_generated_sections_bound
-- name    : GlobalTheory.T.adelic_metric_generated_sections_bound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T18:52:38.24631+00:00
-- url     : https://prove2.me/theorems/4f6110fa-9c06-5053-a067-2b1be50b3fcd
-- title:
--   T: adelic metric generated sections bound
-- statement:
--   The T construction uses the adelic metric generated sections bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicMetricGeneratedSectionsBoundStatement.lean#L9-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicMetricGeneratedSectionsBoundStatement.lean#L9-L20

import Mathlib
import Definitions.hex_1f.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicMetricGeneratedSectionsBound
import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_e5.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicMetricGeneratedSectionsBoundStatement
import Theorems.hex_bf.hex_7c.Thm_GlobalTheory_ProjVar_Var_Met_SmoothOn_mPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.ProjVar Formalism.BasicNotions GlobalTheory.TrueGeo
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.adelic_metric_generated_sections_bound : ∀ (F : Type) [Field F] [NumberField F] (C : CxSt F) (Y : Var F) (A : Adl C Y) (k : ℕ+) (x : Y.X),
    IsClosed ({x} : Set Y.X) →
    (∀ y : AlgPt Y, below y.1 = x → {v : HeightOneSpectrum (𝓞 F) | ∃ e : Ext v, A.lg v e y ≠ 0}.Finite) →
    ∀ s : Y.Fn, ((k : ℕ) • A.D).GeneratesAt x s →
    ∀ (α : (F →+* ℂ) → ℝ) (β : HeightOneSpectrum (𝓞 F) → ℝ), (Function.support β).Finite →
    (∀ (σ : F →+* ℂ) (z : Pts Y σ), under z = x →
      Real.exp (-(2 * α σ)) ≤ C.pn Y σ _ (C.mPow Y σ A.D (k : ℕ) (A.m σ)) (C.cx Y σ s) z) →
    (∀ (v : HeightOneSpectrum (𝓞 F)) (e : Ext v) (y : AlgPt Y), below y.1 = x →
      Real.exp (-β v) ≤ e.w (valAt y.1 (s * (eqn A.D x : Y.Fn) ^ (k : ℕ))) * Real.exp ((k : ℕ) * A.lg v e y)) →
    A.ht x ≤ (∑ σ : F →+* ℂ, (α σ + (k : ℕ) * (A.n : ℕ) * A.ci (InfinitePlace.mk σ)) + ∑ᶠ v, β v) /
      ((k : ℕ) * (A.n : ℕ) * (Module.finrank ℚ F : ℝ)) := by sorry
