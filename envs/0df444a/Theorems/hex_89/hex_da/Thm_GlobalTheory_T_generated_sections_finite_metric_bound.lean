-- Prove2me | Theorems.hex_89.hex_da.Thm_GlobalTheory_T_generated_sections_finite_metric_bound
-- name    : GlobalTheory.T.generated_sections_finite_metric_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T18:52:05.92186+00:00
-- url     : https://prove2.me/theorems/89da875b-ae95-51bd-941d-95685511a901
-- title:
--   T: generated sections finite metric bound
-- statement:
--   The T construction uses the generated sections finite metric bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeneratedSectionsFiniteMetricBoundStatement.lean#L9-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeneratedSectionsFiniteMetricBoundStatement.lean#L9-L16

import Mathlib
import Definitions.hex_d2.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratedSectionsFiniteMetricBound
import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_30.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratedSectionsFiniteMetricBoundStatement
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

theorem GlobalTheory.T.generated_sections_finite_metric_bound : ∀ (F : Type) [Field F] [NumberField F] (C : CxSt F) (Y : Var F) (A : Adl C Y) (M : Model Y)
    (L : GlobalTheory.HermLB M.p) (k : ℕ+), A.Induced M L k 0 → ∀ (N : ℕ) (s : Fin N → Y.Fn),
    (∀ i, s i ∈ Y.H0 ((k : ℕ) • A.D)) → (∀ x : Y.X, ∃ i, ((k : ℕ) • A.D).GeneratesAt x (s i)) →
    ∃ c : HeightOneSpectrum (𝓞 F) → ℝ, (Function.support c).Finite ∧
      ∀ (v : HeightOneSpectrum (𝓞 F)) (e : Ext v) (y : AlgPt Y), ∃ j,
        Real.exp (-c v) ≤ e.w (valAt y.1 (s j * (eqn A.D (below y.1) : Y.Fn) ^ (k : ℕ))) *
          Real.exp ((k : ℕ) * A.lg v e y) := by sorry
