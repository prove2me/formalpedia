-- Prove2me | Theorems.hex_61.hex_68.Thm_GlobalTheory_FibreSpread_exists_descend
-- name    : GlobalTheory.FibreSpread.exists_descend
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:25:33.610401+00:00
-- url     : https://prove2.me/theorems/6168f356-db3f-513b-b478-c8b7012115d2
-- title:
--   Fibre Spread: exists descend
-- statement:
--   The Fibre Spread construction uses the exists descend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteTypeModelSameFibre.lean#L24-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteTypeModelSameFibre.lean#L24-L49

import Mathlib
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfRingHom
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MorphismsSpreadOutToFgSubalgebra
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_b1.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteTypeModelSameFibre
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_83.hex_71.Thm_GlobalTheory_ActDescent_exists_descend
import Theorems.hex_59.hex_ca.Thm_GlobalTheory_DescendIso_exists_descend
import Theorems.hex_f5.hex_89.Thm_GlobalTheory_GtDescent_exists_descend
import Theorems.hex_99.hex_7b.Thm_GlobalTheory_LinDescent_FunctionsAreInvariants_exists_descend
import Theorems.hex_79.hex_a3.Thm_GlobalTheory_LinDescent_LocTransitive_exists_descend
import Theorems.hex_5d.hex_0f.Thm_GlobalTheory_UT_PullDescent_exists_descend
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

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
open CategoryTheory AlgebraicGeometry Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.BdDim GlobalTheory.Spread
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.FibreSpread

theorem GlobalTheory.FibreSpread.exists_descend {K Ω : Type} [CommRing K] [CommRing Ω] [Algebra K Ω] (A B : Over (Sp K))
    [QuasiCompact A.hom] [QuasiSeparated A.hom] [LocallyOfFinitePresentation B.hom]
    (f : (Over.pullback (spMap (algebraMap K Ω))).obj A ⟶ (Over.pullback (spMap (algebraMap K Ω))).obj B) :
    ∃ R : Subalgebra K Ω, R.FG ∧ ∀ L : Subalgebra K Ω, R ≤ L →
      ∃ g : (Over.pullback (spMap (algebraMap K L))).obj A ⟶ (Over.pullback (spMap (algebraMap K L))).obj B,
        f.left ≫ bcMap B.hom L.val = bcMap A.hom L.val ≫ g.left := by sorry
