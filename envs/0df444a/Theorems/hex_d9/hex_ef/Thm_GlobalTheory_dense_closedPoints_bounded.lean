-- Prove2me | Theorems.hex_d9.hex_ef.Thm_GlobalTheory_dense_closedPoints_bounded
-- name    : GlobalTheory.dense_closedPoints_bounded
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T18:42:31.864175+00:00
-- url     : https://prove2.me/theorems/d9efd475-4aa5-50cb-aa1a-1e3e472a7878
-- title:
--   Global Theory: dense closed Points bounded
-- statement:
--   The Global Theory construction uses the dense closed Points bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DensePointsRegularBoundedValues.lean#L23-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DensePointsRegularBoundedValues.lean#L23-L138

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_c2.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherCoordinatesSInfRootsOfUnityEqBot
import Definitions.hex_2d.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormRootLeMaxOneSumNormCoeff
import Definitions.hex_f8.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UltrametricRootLe
import Definitions.hex_38.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseFromSpecImageOfSInfAsIdealEqBot
import Definitions.hex_76.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedFromSpecOfIsMaximal
import Definitions.hex_9f.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSupportSumLogMaxOneAdicAbv
import Definitions.hex_6a.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WAddLeMax
import Definitions.hex_c2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTypeRestrictAffineOpen
import Definitions.hex_0e.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GermTopStalkClosedPointTo
import Definitions.hex_9a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensePointsRegularBoundedValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.ProjVar Formalism.BasicNotions GlobalTheory.TrueGeo
open GlobalTheory

theorem GlobalTheory.dense_closedPoints_bounded : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (N : ℕ) (f : Fin N → Y.Fn),
  (∃ U : Y.X.Opens, (U : Set Y.X).Nonempty ∧ ∀ x ∈ U, ∀ i, RegAt x (f i)) →
  ∃ S : Set Y.X, (∀ x ∈ S, IsClosed ({x} : Set Y.X)) ∧ Dense S ∧ (∀ x ∈ S, ∀ i, RegAt x (f i)) ∧
    ∃ (a : ℝ) (b : HeightOneSpectrum (𝓞 F) → ℝ), (Function.support b).Finite ∧ ∀ x ∈ S,
      (∀ (σ : F →+* ℂ) (z : Pts Y σ), under z = x → ∀ i, ‖ratVal (f i) z‖ ≤ a) ∧
      (∀ (v : HeightOneSpectrum (𝓞 F)) (e : Ext v) (y : AlgPt Y), below y.1 = x → ∀ i,
        e.w (valAt y.1 (f i)) ≤ Real.exp (b v)) := by sorry
