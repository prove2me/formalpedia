-- Prove2me | Theorems.hex_80.hex_5a.Thm_UpperTheory_V_Loc_Thick_trace_eq
-- name    : UpperTheory.V.Loc.Thick.trace_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:28:37.256301+00:00
-- url     : https://prove2.me/theorems/805a1369-adcb-4719-93b3-d73674b20802
-- title:
--   Thick: trace eq
-- statement:
--   The Thick construction uses the trace eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TypeDeformAlg.lean#L7-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TypeDeformAlg.lean#L7-L43

import Mathlib
import Definitions.hex_7e.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TypeDeformAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.Thick

theorem UpperTheory.V.Loc.Thick.trace_eq {R R' n : Type} [CommRing R] [CommRing R'] [Fintype n] [DecidableEq n] (p : R →+* R')
    (hp : ∀ a, p a = 0 → IsNilpotent a) (N : ℕ) (hN : IsUnit (N : R)) (M M' : Matrix n n R)
    (hM : M ^ N = 1) (hM' : M' ^ N = 1) (h : p.mapMatrix M = p.mapMatrix M') : M.trace = M'.trace := by sorry
