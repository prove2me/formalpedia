-- Prove2me | Theorems.hex_70.hex_b8.Thm_GlobalTheory_AmpleLocal_sec_tr
-- name    : GlobalTheory.AmpleLocal.sec_tr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:47:00.929667+00:00
-- url     : https://prove2.me/theorems/70b80ec5-cf94-5dd7-88db-a0c51fbb2c09
-- title:
--   Ample Local: sec tr
-- statement:
--   The Ample Local construction uses the sec tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/RelAmpleOfLocallyOnBase.lean#L267-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/RelAmpleOfLocallyOnBase.lean#L267-L271

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsOneAddKill
import Definitions.hex_97.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RelAmpleOfLocallyOnBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AmpleLocal
variable {X Y Z : Scheme.{0}}
variable {P : LB Y}

theorem GlobalTheory.AmpleLocal.sec_tr (s : LB.Sec P) (y : Y) {k k' : P.ι} (hk : y ∈ P.U k) (hk' : y ∈ P.U k') :
    gs (𝟙 Y) y _ (s.f k) = (gm (𝟙 Y) y _ (P.g k k')).val * gs (𝟙 Y) y _ (s.f k') := by sorry
