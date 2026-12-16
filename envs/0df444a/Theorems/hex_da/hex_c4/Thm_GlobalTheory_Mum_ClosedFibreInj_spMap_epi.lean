-- Prove2me | Theorems.hex_da.hex_c4.Thm_GlobalTheory_Mum_ClosedFibreInj_spMap_epi
-- name    : GlobalTheory.Mum.ClosedFibreInj.spMap_epi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:31:16.226174+00:00
-- url     : https://prove2.me/theorems/dac4c537-f375-5a75-bed0-2aa02ee58a10
-- title:
--   Closed Fibre Inj: sp Map epi
-- statement:
--   The Closed Fibre Inj construction uses the sp Map epi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosedFibreFieldPointsInjectiveProjectiveMap.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosedFibreFieldPointsInjectiveProjectiveMap.lean#L13-L19

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_19.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFibreFieldPointsInjectiveProjectiveMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.ClosedFibreInj

theorem GlobalTheory.Mum.ClosedFibreInj.spMap_epi {K L : Type} [Field K] [Field L] (f : K →+* L) : Epi (spMap f) := by sorry
