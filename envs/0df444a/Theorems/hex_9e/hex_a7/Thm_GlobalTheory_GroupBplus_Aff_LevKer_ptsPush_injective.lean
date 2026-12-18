-- Prove2me | Theorems.hex_9e.hex_a7.Thm_GlobalTheory_GroupBplus_Aff_LevKer_ptsPush_injective
-- name    : GlobalTheory.GroupBplus.Aff.LevKer.ptsPush_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T23:20:19.850637+00:00
-- url     : https://prove2.me/theorems/9ea70c53-809b-5ff9-8088-9c2ecf12dc6b
-- title:
--   Lev Ker: pts Push injective
-- statement:
--   The Lev Ker construction uses the pts Push injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelStructureMultiplicationMap.lean#L77-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelStructureMultiplicationMap.lean#L77-L79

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

theorem GlobalTheory.GroupBplus.Aff.LevKer.ptsPush_injective {R A B C : Type} [CommRing R] [CommRing A] [Bialgebra R A] [CommRing B] [Algebra R B]
    [CommRing C] [Algebra R C] (φ : B →ₐ[R] C) (h : Function.Injective φ) : Function.Injective (ptsPush A φ) := by sorry
