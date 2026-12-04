-- Prove2me | Theorems.hex_61.hex_5a.Thm_UpperTheory_V_Ws_Pp_mul_adj_self
-- name    : UpperTheory.V.Ws.Pp.mul_adj_self
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:35:38.297483+00:00
-- url     : https://prove2.me/theorems/615a840a-0024-5fdb-b02e-28aaca6ef16a
-- title:
--   Pp: mul adj self
-- statement:
--   The Pp construction uses the mul adj self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/SymplecticIwahori/AdjMulSelf.lean#L50-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/SymplecticIwahori/AdjMulSelf.lean#L50-L50

import Definitions.hex_79.hex_b6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_SymplecticIwahori_OfMap
import Definitions.hex_70.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_SgnMulSelf
import Definitions.hex_bf.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_SymplecticIwahori_AdjMulSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.GradeZeroInterpolatingElement
open UpperTheory UpperTheory.V UpperTheory.V.Ws UpperTheory.V.Ws.Pp
variable {R : Type} [CommRing R]

theorem UpperTheory.V.Ws.Pp.mul_adj_self {u : M4 R} (h : IsGSp 1 u) : u * adj u = 1 := by sorry
