-- Prove2me | Theorems.hex_4f.hex_a8.Thm_GlobalTheory_Mean4O_Cover_RegCrit_exists_horizPt
-- name    : GlobalTheory.Mean4O.Cover.RegCrit.exists_horizPt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:15:46.799388+00:00
-- url     : https://prove2.me/theorems/4fa832a0-36f5-50c1-81b7-3784407a3e26
-- title:
--   Reg Crit: exists horiz Pt
-- statement:
--   The Reg Crit construction uses the exists horiz Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RegularOfIntegralValuationBound.lean#L21-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RegularOfIntegralValuationBound.lean#L21-L84

import Mathlib
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetric
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Definitions.hex_f3.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsZeroOfInvOfNotRegularNormalStatement
import Definitions.hex_1c.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExtPlaceOfNeZeroMaximalStatement
import Definitions.hex_84.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExtPointSpecializingOutsideBasicOpen
import Definitions.hex_67.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularOfValuationBoundedAtPoints
import Definitions.hex_a2.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularOfIntegralValuationBound
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint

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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.Cover GlobalTheory.Mean4O.Cover.RegCrit
open GlobalTheory.TrueGeo.HorizPt

theorem GlobalTheory.Mean4O.Cover.RegCrit.exists_horizPt {F : Type} [Field F] [NumberField F] {Y : Var F} (V : Cover Y) (W : V.X.Opens) (z : V.X)
    (g : Γ(V.X, W)) (hz : z ∈ W) (hg : g ≠ 0) (hzg : z ∉ V.X.basicOpen g) :
    ∃ (v : HeightOneSpectrum (𝓞 F)) (e : Ext v) (y : Sp (AlgebraicClosure F) ⟶ V.G) (yt : Sp e.O ⟶ V.X),
      y ≫ V.π ≫ Y.str = spMap (algebraMap F (AlgebraicClosure F)) ∧ spMap e.O.subtype ≫ yt = y ≫ V.j ∧
      ⊤ ≤ yt ⁻¹ᵁ W ∧ yt (IsLocalRing.closedPoint e.O) ∉ V.X.basicOpen g ∧ below (y ≫ V.j) ∈ V.X.basicOpen g := by sorry
