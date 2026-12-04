-- Prove2me | Theorems.hex_9e.hex_44.Thm_GlobalTheory_Amb_exists_twist_map
-- name    : GlobalTheory.Amb.exists_twist_map
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:49:11.211881+00:00
-- url     : https://prove2.me/theorems/9e441369-21c6-54ac-9865-d6c85b601caa
-- title:
--   Amb: exists twist map
-- statement:
--   The Amb construction uses the exists twist map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ArakelovSingularities/ExistsTwistMap.lean#L19-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ArakelovSingularities/ExistsTwistMap.lean#L19-L32

import Mathlib
import Definitions.hex_db.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSecOfLeChart
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_0d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EffOfSec
import Definitions.hex_ca.hex_2d.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_ExistsTwistMap
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_0d.hex_67.Thm_GlobalTheory_ProjSpace_O1_isLB
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull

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
open AlgebraicGeometry CategoryTheory
open ReciprocityTheory.ChartRestriction.G.Semi (LB)
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace LBIso IsProjOver)
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace
open GlobalTheory GlobalTheory.Amb

theorem GlobalTheory.Amb.exists_twist_map {k : Type} [CommRing k] {X : Scheme.{0}} {n : ℕ} (e : X ⟶ PSpace k n) [IsClosedImmersion e]
    (M : LB X) (hM : M.IsLB) :
    ∃ (t r : ℕ) (g : X ⟶ PSpace k r), g ≫ PSpace.str k r = e ≫ PSpace.str k n ∧
      cls ((O1 k r).pull g) (LB.isLB_pull (O1_isLB k r) g) =
        cls M hM + (t : ℤ) • cls ((O1 k n).pull e) (LB.isLB_pull (O1_isLB k n) e) := by sorry
