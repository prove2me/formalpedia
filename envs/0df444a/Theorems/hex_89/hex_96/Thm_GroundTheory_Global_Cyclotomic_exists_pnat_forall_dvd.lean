-- Prove2me | Theorems.hex_89.hex_96.Thm_GroundTheory_Global_Cyclotomic_exists_pnat_forall_dvd
-- name    : GroundTheory.Global.Cyclotomic.exists_pnat_forall_dvd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:48:50.003529+00:00
-- url     : https://prove2.me/theorems/8996943e-a558-5d34-818c-2dc43d6b6816
-- title:
--   Cyclotomic: exists pnat forall dvd
-- statement:
--   The Cyclotomic construction uses the exists pnat forall dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/DegreeLift.lean#L17-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/DegreeLift.lean#L17-L69

import Mathlib
import Definitions.hex_15.hex_71.Def_GroundTheory_GlobalFields_GlobalReciprocity_PrimesAbove
import Definitions.hex_fb.hex_87.Def_GroundTheory_GlobalFields_GlobalReciprocity_DegreeLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Cyclotomic
open IsDedekindDomain NumberField IntermediateField GroundTheory.LocalField.Abstract ProfiniteInteger
open scoped Pointwise GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section

theorem GroundTheory.Global.Cyclotomic.exists_pnat_forall_dvd (t : ℤ̂) (ht : ∀ q : Nat.Primes, toPadicInt q t ≠ 0) {g : ℕ}
    (hg : 0 < g) : ∃ m : ℕ+, ∀ k : ℤ, proj m ((k : ℤ̂) * t) = 0 → (g : ℤ) ∣ k := by sorry
