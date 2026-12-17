-- Prove2me | Theorems.hex_94.hex_fa.Thm_GlobalTheory_DualOpen_isLocalRing_dualNumber_field
-- name    : GlobalTheory.DualOpen.isLocalRing_dualNumber_field
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:15:56.229163+00:00
-- url     : https://prove2.me/theorems/94fa5f88-9fa4-55b1-a368-d66cf9f0848a
-- title:
--   Dual Open: is Local Ring dual Number field
-- statement:
--   The Dual Open construction uses the is Local Ring dual Number field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveFamilyOfTrivialModEpsilon.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveFamilyOfTrivialModEpsilon.lean#L16-L24

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_9d.hex_78.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotIsIsoSpMapDnFst
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_34.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdditiveLineBundleFamilyOfGeometricFibresStatement
import Definitions.hex_66.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveFamilyOfTrivialModEpsilon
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon GlobalTheory.DualOpen
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DualOpen

theorem GlobalTheory.DualOpen.isLocalRing_dualNumber_field (k : Type) [Field k] : IsLocalRing (DualNumber k) := by sorry
