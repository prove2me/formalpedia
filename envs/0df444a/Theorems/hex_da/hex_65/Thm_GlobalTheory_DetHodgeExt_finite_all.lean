-- Prove2me | Theorems.hex_da.hex_65.Thm_GlobalTheory_DetHodgeExt_finite_all
-- name    : GlobalTheory.DetHodgeExt.finite_all
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:58:06.289961+00:00
-- url     : https://prove2.me/theorems/da657ab8-1d68-5039-8ac0-8c3b628309fc
-- title:
--   Det Hodge Ext: finite all
-- statement:
--   The Det Hodge Ext construction uses the finite all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothExtensionOfPhaseFunction.lean#L203-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothExtensionOfPhaseFunction.lean#L203-L224

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_b4.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialSmoothOffBoundary
import Definitions.hex_22.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsLnRatioMetLe
import Definitions.hex_8b.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPreconnectedComplexPointsOpenVariety
import Definitions.hex_b3.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlatSectionEqHorizontalGenerator
import Definitions.hex_21.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricConjugationSymmetry
import Definitions.hex_18.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FamilyMetricsSmooth
import Definitions.hex_ca.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotIsBettiZero
import Definitions.hex_0d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothExtensionOfPhaseFunction
import Theorems.hex_55.hex_6b.Thm_GlobalTheory_FlatDegreeCompare_ClaimOrd_down
import Theorems.hex_2e.hex_9d.Thm_GlobalTheory_MatchTerm_Cl_down
import Theorems.hex_1c.hex_b6.Thm_GlobalTheory_TateIsoFieldExt_down
import Theorems.hex_12.hex_08.Thm_GlobalTheory_TrueGeo_ExtConj_pts
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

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
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open GlobalTheory.ShFam.Hor GlobalTheory.Mean4O
open scoped ComplexOrder Classical
open GlobalTheory GlobalTheory.DetHodgeExt
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ} (x : ToroidalCompactificationData s) (Φ : s.Flag) (k : s.Comp)
  (τ : D.what₂.Tau) {φ : (Φ.C k).Y.Fn} (hφ : IsFlat (Φ.C k) (DV.tauEmb D τ) φ)
include hφ
omit hφ

theorem GlobalTheory.DetHodgeExt.finite_all {u : (Φ.C k).Y.Fnˣ} (hu : ∀ y, (divOf (Φ.C k) (detEx S τ)).IsEqn y u) (σ : D.what₂.LL →+* ℂ) :
    ∃ V : Set ℝ, V.Finite ∧ ∀ p : (Φ.C k).Y.pts σ, ¬ LiesIn ((Φ.C k).down p) (genBd s.T.Z) →
      Var.Met.h (metsOf x Φ k none σ (detEx S τ)) u p ∈ V := by sorry
