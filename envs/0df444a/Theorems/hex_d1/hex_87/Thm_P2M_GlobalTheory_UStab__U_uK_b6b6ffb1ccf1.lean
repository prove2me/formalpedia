-- Prove2me | Theorems.hex_d1.hex_87.Thm_P2M_GlobalTheory_UStab__U_uK_b6b6ffb1ccf1
-- name    : P2M_GlobalTheory_UStab__U_uK_b6b6ffb1ccf1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:31:05.769811+00:00
-- url     : https://prove2.me/theorems/d18712ad-d4f6-5408-9dd4-64fee1e53192
-- title:
--   P2 M Global Theory UStab  U u K b6b6ffb1ccf1: P2 M Global Theory UStab  U u K b6b6ffb1ccf1
-- statement:
--   The P2 M Global Theory UStab  U u K b6b6ffb1ccf1 construction uses the P2 M Global Theory UStab  U u K b6b6ffb1ccf1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnitaryConjugateLocal.lean#L105-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnitaryConjugateLocal.lean#L105-L107

import Mathlib
import Definitions.hex_5b.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LandherrCSA
import Definitions.hex_39.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryConjugateLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UStab
open GlobalTheory.HermCSA NumberField
open scoped TensorProduct
variable {C : Type} [Ring C] (s : C →+ C) (hm : ∀ x y, s (x * y) = s y * s x) (hi : ∀ x, s (s x) = x)
  (K : Type) [CommRing K]
include hm hi

theorem P2M_GlobalTheory_UStab__U_uK_b6b6ffb1ccf1 (x : Cˣ) :
    σU (sK s K) (sK_mul s K hm) (sK_sK s K hi) (uK K x) = uK K (σU s hm hi x) := by sorry

alias «GlobalTheory».«UStab».«σU_uK» := P2M_GlobalTheory_UStab__U_uK_b6b6ffb1ccf1
