-- Prove2me | Theorems.hex_cc.hex_1c.Thm_ReciprocityTheory_Cheb_pow_apply_zeta_eq_units_pow
-- name    : ReciprocityTheory.Cheb.pow_apply_zeta_eq_units_pow
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T06:16:31.461796+00:00
-- url     : https://prove2.me/theorems/cc1ce18f-1978-44ab-84d7-7b0eaad8fbc5
-- title:
--   Cheb: pow apply zeta eq units pow
-- statement:
--   The Cheb construction uses the pow apply zeta eq units pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/Chebotarev/CrossFix.lean#L38-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/Chebotarev/CrossFix.lean#L38-L42

import Mathlib
import Definitions.hex_b2.hex_21.Def_ReciprocityTheory_Chebotarev_CrossFix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Polynomial
open ReciprocityTheory ReciprocityTheory.Cheb
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    [IsGalois ℚ K] [IsGalois ℚ M]

theorem ReciprocityTheory.Cheb.pow_apply_zeta_eq_units_pow {l : ℕ} [NeZero l] {ζ : M} (hζ : IsPrimitiveRoot ζ l) (τ : (ZMod l)ˣ)
    (g : Gal(M/ℚ)) (hgζ : g ζ = ζ ^ (τ : ZMod l).val) (m : ℕ) :
    (g ^ m) ζ = ζ ^ (((τ ^ m : (ZMod l)ˣ) : ZMod l).val) := by sorry
