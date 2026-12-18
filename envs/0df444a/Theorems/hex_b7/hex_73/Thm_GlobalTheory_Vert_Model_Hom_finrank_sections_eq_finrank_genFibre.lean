-- Prove2me | Theorems.hex_b7.hex_73.Thm_GlobalTheory_Vert_Model_Hom_finrank_sections_eq_finrank_genFibre
-- name    : GlobalTheory.Vert.Model.Hom.finrank_sections_eq_finrank_genFibre
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:43:31.037513+00:00
-- url     : https://prove2.me/theorems/b7730399-a3be-5e4f-8729-2b4620e6dd7a
-- title:
--   Hom: finrank sections eq finrank gen Fibre
-- statement:
--   The Hom construction uses the finrank sections eq finrank gen Fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteFreeRankGenericFibre.lean#L15-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteFreeRankGenericFibre.lean#L15-L72

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_7b.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_BaseChangeKernels_Affine
import Definitions.hex_f2.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFreeRankGenericFibre
import Theorems.hex_79.hex_1f.Thm_Formalism_L2_Pj_genFibre
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.Twist
open GlobalTheory GlobalTheory.Vert GlobalTheory.Vert.Model GlobalTheory.Vert.Model.Hom
set_option backward.isDefEq.respectTransparency false

theorem GlobalTheory.Vert.Model.Hom.finrank_sections_eq_finrank_genFibre : ∀ (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (B B' : GlobalTheory.Vert.Model O) (f : GlobalTheory.Vert.Model.Hom B' B)
    (V : B.X.Opens), (V : Set B.X).Nonempty → IsAffineOpen V → IsAffineOpen (f.f ⁻¹ᵁ V) →
    (letI := (f.f.app V).hom.toAlgebra; Module.Free Γ(B.X, V) Γ(B'.X, f.f ⁻¹ᵁ V) →
      Module.Finite Γ(B.X, V) Γ(B'.X, f.f ⁻¹ᵁ V) →
      Module.finrank Γ(B.X, V) Γ(B'.X, f.f ⁻¹ᵁ V) = Module.finrank f.fnField Γ(f.genFibre, ⊤)) := by sorry
