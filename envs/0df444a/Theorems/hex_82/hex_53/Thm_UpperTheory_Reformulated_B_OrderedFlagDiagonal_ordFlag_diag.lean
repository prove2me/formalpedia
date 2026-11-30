-- Prove2me | Theorems.hex_82.hex_53.Thm_UpperTheory_Reformulated_B_OrderedFlagDiagonal_ordFlag_diag
-- name    : UpperTheory.Reformulated.B.OrderedFlagDiagonal.ordFlag_diag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:25:26.686361+00:00
-- url     : https://prove2.me/theorems/8253fe3b-5917-4241-9ed6-58dede799907
-- title:
--   Ordered Flag Diagonal: ord Flag diag
-- statement:
--   The Ordered Flag Diagonal construction uses the ord Flag diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/OrderedFlagDiagonal.lean#L7-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/OrderedFlagDiagonal.lean#L7-L27

import Mathlib
import Definitions.hex_30.hex_43.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_OrderedFlagDiagonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Reformulated UpperTheory.Reformulated.B UpperTheory.Reformulated.B.OrderedFlagDiagonal
variable {K : Type} [Field K]

theorem UpperTheory.Reformulated.B.OrderedFlagDiagonal.ordFlag_diag (c : Fin 4 → K) (hc : Function.Injective c) (X : M4 K)
    (hX : X.charpoly = ∏ j, (Polynomial.X - Polynomial.C (c j))) :
    ∃ P : (M4 K)ˣ, X * (P : M4 K) = (P : M4 K) * Matrix.diagonal c := by sorry
