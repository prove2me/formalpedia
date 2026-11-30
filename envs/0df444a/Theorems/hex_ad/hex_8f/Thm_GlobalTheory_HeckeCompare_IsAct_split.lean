-- Prove2me | Theorems.hex_ad.hex_8f.Thm_GlobalTheory_HeckeCompare_IsAct_split
-- name    : GlobalTheory.HeckeCompare.IsAct.split
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T16:36:57.140489+00:00
-- url     : https://prove2.me/theorems/ad8f1c8e-350d-46be-855b-febe58f9ce52
-- title:
--   Is Act: split
-- statement:
--   The Is Act construction uses the split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/NatCastMemConj.lean#L98-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/NatCastMemConj.lean#L98-L99

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_0c.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUnimodDiv
import Definitions.hex_11.hex_05.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NatCastMemConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HeckeCompare
variable {O Q : Type} [CommRing O] [CommGroup Q] {ρ : O → Q →* Q}

theorem GlobalTheory.HeckeCompare.IsAct.split (h : IsAct ρ) {a b : O} (hab : a + b = 1) (x : Q) : ρ a x * ρ b x = x := by sorry
