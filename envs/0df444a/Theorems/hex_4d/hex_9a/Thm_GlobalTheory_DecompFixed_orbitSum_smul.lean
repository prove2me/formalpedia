-- Prove2me | Theorems.hex_4d.hex_9a.Thm_GlobalTheory_DecompFixed_orbitSum_smul
-- name    : GlobalTheory.DecompFixed.orbitSum_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:01:21.00801+00:00
-- url     : https://prove2.me/theorems/4d9a1d37-0446-55b5-9ec9-681d7aae9be5
-- title:
--   Decomp Fixed: orbit Sum smul
-- statement:
--   The Decomp Fixed construction uses the orbit Sum smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsApproxIntegralClosure.lean#L113-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsApproxIntegralClosure.lean#L113-L125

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
open Pointwise IsLocalRing
variable {A B G : Type} [CommRing A] [CommRing B] [Algebra A B] [Group G] [Finite G]
  [MulSemiringAction G B] [SMulCommClass G A B]

theorem GlobalTheory.DecompFixed.orbitSum_smul [Fintype G] [DecidableEq B] (w : B) (g : G) :
    g • (∑ z ∈ Finset.univ.image (fun h : G => h • w), z) =
      ∑ z ∈ Finset.univ.image (fun h : G => h • w), z := by sorry
