-- Prove2me | Theorems.hex_95.hex_e5.Thm_GlobalTheory_HtLocBound_htLoc
-- name    : GlobalTheory.HtLocBound.htLoc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:02:26.192356+00:00
-- url     : https://prove2.me/theorems/95e5bc4a-20f9-5f4b-a8bd-78f13550bbe7
-- title:
--   Ht Loc Bound: ht Loc
-- statement:
--   The Ht Loc Bound construction uses the ht Loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RegularFunctionsBoundClosePoints.lean#L52-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RegularFunctionsBoundClosePoints.lean#L52-L127

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_67.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerOfInducedBundleGenerated
import Definitions.hex_70.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricPow
import Definitions.hex_cf.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinitePlacesLgNeZero
import Definitions.hex_e5.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicMetricGeneratedSectionsBoundStatement
import Definitions.hex_76.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratedSectionsMetricLowerBoundStatement
import Definitions.hex_30.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratedSectionsFiniteMetricBoundStatement
import Definitions.hex_e6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularFunctionsBoundClosePoints
import Theorems.hex_77.hex_02.Thm_GlobalTheory_SS_AmpCub_ample
import Theorems.hex_91.hex_03.Thm_GlobalTheory_VeryAmplePow_ample
import Theorems.hex_db.hex_37.Thm_GlobalTheory_ZH_WeightBound_support
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HtLocBound

theorem GlobalTheory.HtLocBound.htLoc : ∀ (F : Type) [Field F] [NumberField F] (C : CxSt F) (Y : Var F) (A : Adl C Y), Y.ample A.D →
  (∃ (M : Model Y) (L : GlobalTheory.HermLB M.p) (q : ℕ+), A.Induced M L q 0) → (∀ σ, C.mSmooth Y σ A.D (A.m σ)) →
  ∃ (N : ℕ) (f : Fin N → Y.Fn), (∃ U : Y.X.Opens, (U : Set Y.X).Nonempty ∧ ∀ x ∈ U, ∀ i, RegAt x (f i)) ∧
    ∀ (a : ℝ) (b : HeightOneSpectrum (𝓞 F) → ℝ), (Function.support b).Finite →
      ∃ K : ℝ, ∀ x : Y.X, IsClosed ({x} : Set Y.X) → (∀ i, RegAt x (f i)) →
        (∀ (σ : F →+* ℂ) (z : Pts Y σ), under z = x → ∀ i, ‖ratVal (f i) z‖ ≤ a) →
        (∀ (v : HeightOneSpectrum (𝓞 F)) (e : Ext v) (y : AlgPt Y), below y.1 = x → ∀ i,
          e.w (valAt y.1 (f i)) ≤ Real.exp (b v)) →
        A.ht x ≤ K := by sorry
