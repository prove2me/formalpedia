-- Prove2me | Theorems.hex_d5.hex_22.Thm_DiscreteGroups_sglob_DzType_valuation_unitri_lt
-- name    : DiscreteGroups.sglob.DzType.valuation_unitri_lt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:29:32.714933+00:00
-- url     : https://prove2.me/theorems/d522e5fc-6bf6-4308-b5b2-525ff20dd7d8
-- title:
--   Dz Type: valuation unitri lt
-- statement:
--   The Dz Type construction uses the valuation unitri lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/ValuationUnitriLt.lean#L7-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/ValuationUnitriLt.lean#L7-L72

import Mathlib
import Definitions.hex_ae.hex_50.Def_Development_DiscreteGroups_GlobalIrreducibility_ValuationUnitriLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
open Matrix

theorem DiscreteGroups.sglob.DzType.valuation_unitri_lt {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) {m : ℕ}
    (L U : Matrix (Fin m) (Fin m) K) (hL : ∀ i j, i < j → L i j = 0) (hU1 : ∀ i, U i i = 1)
    (hU0 : ∀ i j, j < i → U i j = 0) (hX : ∀ i j, v ((L * U) i j) ≤ 1) (hXd : ∀ i, v ((L * U) i i) = 1)
    (hXu : ∀ i j, i < j → v ((L * U) i j) < 1) : ∀ i j, i < j → v (U i j) < 1 := by sorry
