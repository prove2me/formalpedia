-- Prove2me | Theorems.hex_70.hex_56.Thm_GlobalTheory_VertDegProj_exists_goodOpen
-- name    : GlobalTheory.VertDegProj.exists_goodOpen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:30:45.72835+00:00
-- url     : https://prove2.me/theorems/7056388d-a4de-5178-8d37-14d70a78f22a
-- title:
--   Vert Deg Proj: exists good Open
-- statement:
--   The Vert Deg Proj construction uses the exists good Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CapDegreeFinitePullback.lean#L24-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CapDegreeFinitePullback.lean#L24-L32

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_87.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFlatLocusCodimBoundStatement
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFlatCoverExtensionStatement
import Definitions.hex_c9.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackTwistedSectionIsoStatement
import Definitions.hex_67.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackVerticalDivisorIsoStatement
import Definitions.hex_66.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupportPullbackEqPreimageStatement
import Definitions.hex_98.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteSetDimDropClosedStatement
import Definitions.hex_8a.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapDegreeFinitePullback
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_94.hex_a9.Thm_GlobalTheory_SS_TorusSlice_exists_goodOpen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.Twist
open GlobalTheory GlobalTheory.VertDegProj

theorem GlobalTheory.VertDegProj.exists_goodOpen {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (B B' : Vert.Model O) (f : Vert.Model.Hom B' B) (hB : GlobalTheory.IsNormalScheme B.X) (hf : f.relDim = 0) :
    ∃ (U : B.X.Opens) (n : ℕ), 0 < n ∧ f.fibreDeg 1 = n ∧
      topologicalKrullDim ((U : Set B.X)ᶜ : Set B.X) + 1 ≤ (B.relDim : WithBot ℕ∞) ∧
      ∀ x ∈ U, ∃ V : B.X.Opens, x ∈ V ∧ V ≤ U ∧ IsAffineOpen V ∧ IsAffineOpen (f.f ⁻¹ᵁ V) ∧
        (letI := (f.f.app V).hom.toAlgebra
         Module.Free Γ(B.X, V) Γ(B'.X, f.f ⁻¹ᵁ V) ∧ Module.Finite Γ(B.X, V) Γ(B'.X, f.f ⁻¹ᵁ V) ∧
          Module.finrank Γ(B.X, V) Γ(B'.X, f.f ⁻¹ᵁ V) = n) := by sorry
