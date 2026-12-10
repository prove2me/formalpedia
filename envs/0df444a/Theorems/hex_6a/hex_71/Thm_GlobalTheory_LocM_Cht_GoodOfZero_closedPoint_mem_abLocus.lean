-- Prove2me | Theorems.hex_6a.hex_71.Thm_GlobalTheory_LocM_Cht_GoodOfZero_closedPoint_mem_abLocus
-- name    : GlobalTheory.LocM.Cht.GoodOfZero.closedPoint_mem_abLocus
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T14:06:19.071034+00:00
-- url     : https://prove2.me/theorems/6a712ff5-d68a-57fb-bb9c-efbe2b9bcf81
-- title:
--   Good Of Zero: closed Point mem ab Locus
-- statement:
--   The Good Of Zero construction uses the closed Point mem ab Locus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ClosedPointMemAbLocus.lean#L42-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ClosedPointMemAbLocus.lean#L42-L59

import Mathlib
import Definitions.hex_1c.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankEqZeroIff
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_d7.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosedPointMemAbLocus
import Theorems.hex_de.hex_65.Thm_GlobalTheory_KS_AdjDlog_thick
import Theorems.hex_17.hex_8c.Thm_GlobalTheory_KS_InvHom_thick
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Cht GlobalTheory.LocM.Cht.GoodOfZero
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor IsLocalRing
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory

theorem GlobalTheory.LocM.Cht.GoodOfZero.closedPoint_mem_abLocus {R : Type} [CommRing R] [IsLocalRing R] {e : ℕ}
    {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
    (h : IsProper (pullback.snd G.hom (thick R (maximalIdeal R) e))) : closedPoint R ∈ abLocus G := by sorry
