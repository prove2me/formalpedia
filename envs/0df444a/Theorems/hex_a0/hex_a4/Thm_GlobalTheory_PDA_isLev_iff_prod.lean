-- Prove2me | Theorems.hex_a0.hex_a4.Thm_GlobalTheory_PDA_isLev_iff_prod
-- name    : GlobalTheory.PDA.isLev_iff_prod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:05:18.172893+00:00
-- url     : https://prove2.me/theorems/a0a4c6e7-51ef-5c90-92cb-a475b9723cf5
-- title:
--   PDA: is Lev iff prod
-- statement:
--   The PDA construction uses the is Lev iff prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/RatBasisLinearIndependentInt.lean#L65-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/RatBasisLinearIndependentInt.lean#L65-L74

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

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
open DividedPowers
open GlobalTheory GlobalTheory.PDA
variable {B : Type} [CommRing B] {J : Ideal B}
attribute [instance] PDPoly.ring PDPoly.alg
set_option autoImplicit false
open DividedPowers
variable {B : Type} [CommRing B] {J : Ideal B}
attribute [instance] _root_.GlobalTheory.PDA.PDPoly.ring
  _root_.GlobalTheory.PDA.PDPoly.alg

theorem GlobalTheory.PDA.isLev_iff_prod (δ : DividedPowers J) (N : ℕ) :
    _root_.GlobalTheory.PDA.IsLev δ N ↔ ∀ l : List (ℕ × B), (∀ p ∈ l, p.2 ∈ J) →
      N ≤ (l.map Prod.fst).sum → (l.map fun p ↦ δ.dpow p.1 p.2).prod = 0 := by sorry
