-- Prove2me | Theorems.hex_69.hex_50.Thm_GlobalTheory_DecompFixed_prod_orbit_smul
-- name    : GlobalTheory.DecompFixed.prod_orbit_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:03:50.847964+00:00
-- url     : https://prove2.me/theorems/6950c2d4-d5cd-5ee1-b26d-74756ea6f3f8
-- title:
--   Decomp Fixed: prod orbit smul
-- statement:
--   The Decomp Fixed construction uses the prod orbit smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsApproxIntegralClosure.lean#L175-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsApproxIntegralClosure.lean#L175-L182

import Mathlib
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_02.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsApproxIntegralClosure
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DecompFixed
open Pointwise IsLocalRing Polynomial
variable {A B G : Type} [CommRing A] [CommRing B] [Algebra A B] [Group G] [Finite G]
  [MulSemiringAction G B] [SMulCommClass G A B]

theorem GlobalTheory.DecompFixed.prod_orbit_smul {α : Type} [MulAction G α] [Fintype G] [DecidableEq α] (w : α)
    (φ : α → B) (hφ : ∀ (g : G) z, φ (g • z) = g • φ z) (g : G) :
    g • (∏ z ∈ Finset.univ.image (fun h : G => h • w), (X - C (φ z))) =
      ∏ z ∈ Finset.univ.image (fun h : G => h • w), (X - C (φ z)) := by sorry
