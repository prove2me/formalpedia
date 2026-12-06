-- Prove2me | Theorems.hex_da.hex_36.Thm_GroundTheory_PAdicHodge_SenTateChar_eq_zero_of_mem_inertiaGal
-- name    : GroundTheory.PAdicHodge.SenTateChar.eq_zero_of_mem_inertiaGal
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:56:21.305596+00:00
-- url     : https://prove2.me/theorems/da36fc50-a22b-540d-b099-ec97076c69b5
-- title:
--   Sen Tate Char: eq zero of mem inertia Gal
-- statement:
--   The Sen Tate Char construction uses the eq zero of mem inertia Gal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SenTateCharacters.lean#L19-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SenTateCharacters.lean#L19-L75

import Mathlib
import Definitions.hex_ad.hex_a5.Def_GroundTheory_PAdicHodge_SenTateCharTrace
import Definitions.hex_52.hex_95.Def_GroundTheory_PAdicHodge_SenTateCharQp
import Definitions.hex_91.hex_fc.Def_GroundTheory_PAdicHodge_SenTateCharacters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open CyclNorms GroundTheory.LocalField ValuativeRel SenTateChar
variable {p : ℕ} [hp : Fact p.Prime]
open GroundTheory.PAdicHodge.SenTateChar
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K]
  {η : Gal(PadicAlgCl p/K) →* ℤ_[p]ˣ}

theorem GroundTheory.PAdicHodge.SenTateChar.eq_zero_of_mem_inertiaGal (hη : Continuous η) {τ : Gal(PadicAlgCl p/K)}
    (hτ : τ ∈ inertiaGal K) (hτ2 : η τ ∈ unitsOneAdd p 2) (hτ1 : η τ ≠ 1) {x : ℂ_[p]}
    (hx : ∀ σ : Gal(PadicAlgCl p/K), algebraMap ℚ_[p] ℂ_[p] ((η σ : ℤ_[p]) : ℚ_[p]) * (σ • x) = x) :
    x = 0 := by sorry
