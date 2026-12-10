-- Prove2me | Theorems.hex_59.hex_ba.Thm_GlobalTheory_Published_AbelianDeRham_rigid_of_free_of_crystallineDeRham
-- name    : GlobalTheory.Published.AbelianDeRham.rigid_of_free_of_crystallineDeRham
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T04:53:49.053038+00:00
-- url     : https://prove2.me/theorems/59ba435d-935e-5f3c-9ae6-197a044d801e
-- title:
--   Abelian De Rham: rigid of free of crystalline De Rham
-- statement:
--   The Abelian De Rham construction uses the rigid of free of crystalline De Rham property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigidOfFreeOfCrystallineDeRham.lean#L13-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigidOfFreeOfCrystallineDeRham.lean#L13-L27

import Mathlib
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_a1.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidOfFreeOfCrystallineDeRham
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
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.AbelianDeRham

theorem GlobalTheory.Published.AbelianDeRham.rigid_of_free_of_crystallineDeRham : GlobalTheory.Published.AbelianDeRham.Free →
    GlobalTheory.Published.CrystallineDeRham → GlobalTheory.Published.AbelianDeRham.Rigid := by sorry
