-- Prove2me | Theorems.hex_67.hex_f4.Thm_GlobalTheory_GroupBplus_Aff_LevKer_ptsPush_ptsMap
-- name    : GlobalTheory.GroupBplus.Aff.LevKer.ptsPush_ptsMap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-17T23:19:36.147027+00:00
-- url     : https://prove2.me/theorems/67f4c15e-2b41-5c26-bfed-64a50bb0058f
-- title:
--   Lev Ker: pts Push pts Map
-- statement:
--   The Lev Ker construction uses the pts Push pts Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelStructureMultiplicationMap.lean#L90-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelStructureMultiplicationMap.lean#L90-L92

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_e8.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgHomCompEq
import Definitions.hex_49.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointsGroup
import Definitions.hex_46.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelStructureLocalPointsStatement
import Definitions.hex_d0.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianLocalPointDivisibleStatement
import Definitions.hex_82.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteHopfPointsSeparateStatement
import Definitions.hex_2a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelStructureMultiplicationMap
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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff GlobalTheory.GroupBplus.Aff.LevKer
attribute [local instance] GlobalTheory.HopfShear.pointsGroup
attribute [local instance] pointsCommGroup

theorem GlobalTheory.GroupBplus.Aff.LevKer.ptsPush_ptsMap {R A A' C D : Type} [CommRing R] [CommRing A] [Bialgebra R A] [CommRing A'] [Bialgebra R A']
    [CommRing C] [Algebra R C] [CommRing D] [Algebra R D] (ψ : C →ₐ[R] D) (g : A' →ₐc[R] A) (x : WithConv (A →ₐ[R] C)) :
    ptsPush A' ψ (pointsMap C g x) = pointsMap D g (ptsPush A ψ x) := by sorry
