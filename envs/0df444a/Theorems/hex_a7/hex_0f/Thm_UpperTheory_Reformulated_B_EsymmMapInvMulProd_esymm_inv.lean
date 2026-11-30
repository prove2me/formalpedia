-- Prove2me | Theorems.hex_a7.hex_0f.Thm_UpperTheory_Reformulated_B_EsymmMapInvMulProd_esymm_inv
-- name    : UpperTheory.Reformulated.B.EsymmMapInvMulProd.esymm_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:25:19.882215+00:00
-- url     : https://prove2.me/theorems/a70f487e-dfc8-5576-8258-5cef2c93b16d
-- title:
--   Esymm Map Inv Mul Prod: esymm inv
-- statement:
--   The Esymm Map Inv Mul Prod construction uses the esymm inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ElementarySymmetricInverse.lean#L29-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ElementarySymmetricInverse.lean#L29-L47

import Mathlib
import Definitions.hex_7b.hex_57.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ElementarySymmetricInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.EsymmMapInvMulProd.esymm_inv :
    ∀ (s : Multiset ℂ),
    (∀ x ∈ s, x ≠ (0 : ℂ)) →
      ∀ j ≤ s.card, (Multiset.map (fun (x : ℂ) ↦ x⁻¹) s).esymm j * s.prod = s.esymm (s.card - j) := by sorry
