-- Prove2me | Theorems.hex_8a.hex_8f.Thm_GlobalTheory_ZH_WeightBundle_nsmul_eq_zero_of_cast
-- name    : GlobalTheory.ZH.WeightBundle.nsmul_eq_zero_of_cast
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:30:03.796496+00:00
-- url     : https://prove2.me/theorems/8a8f920b-fc01-5f6d-8d6d-2465b23b6a4c
-- title:
--   Weight Bundle: nsmul eq zero of cast
-- statement:
--   The Weight Bundle construction uses the nsmul eq zero of cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/NsmulEqZeroOfCast.lean#L29-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/NsmulEqZeroOfCast.lean#L29-L34

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_a7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSpecializesIsLocalization
import Definitions.hex_69.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemSpanRowsOfForallValuationRing
import Definitions.hex_f7.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NsmulEqZeroOfCast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.WeightBundle

theorem GlobalTheory.ZH.WeightBundle.nsmul_eq_zero_of_cast {r N : ℕ} [NeZero (r * N)] (x : ZMod (r * N))
    (h : ZMod.castHom (dvd_mul_left N r) (ZMod N) x = 0) : r • x = 0 := by sorry
