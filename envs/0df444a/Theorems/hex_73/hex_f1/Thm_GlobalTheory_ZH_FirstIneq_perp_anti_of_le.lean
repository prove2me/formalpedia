-- Prove2me | Theorems.hex_73.hex_f1.Thm_GlobalTheory_ZH_FirstIneq_perp_anti_of_le
-- name    : GlobalTheory.ZH.FirstIneq.perp_anti_of_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:46:43.146745+00:00
-- url     : https://prove2.me/theorems/73f10928-8e5d-5ffd-8a9c-5076a42e94fd
-- title:
--   First Ineq: perp anti of le
-- statement:
--   The First Ineq construction uses the perp anti of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/FfDivFfMemOfSpecializes.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/FfDivFfMemOfSpecializes.lean#L10-L12

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_65.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FfDivFfMemOfSpecializes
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
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.FirstIneq

theorem GlobalTheory.ZH.FirstIneq.perp_anti_of_le {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : ThetaSys o Ω)
    {A B : AddSubgroup S.Gam} (h : A ≤ B) : S.perp B ≤ S.perp A := by sorry
