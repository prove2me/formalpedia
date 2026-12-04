-- Prove2me | Theorems.hex_52.hex_af.Thm_UpperTheory_V_Ws_Pp_IsUp_mul
-- name    : UpperTheory.V.Ws.Pp.IsUp_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:34:54.31897+00:00
-- url     : https://prove2.me/theorems/52af2c44-45ca-5874-a23c-928dd6f5804b
-- title:
--   Pp: Is Up mul
-- statement:
--   The Pp construction uses the Is Up mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/SymplecticIwahori/AdjMulSelf.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/SymplecticIwahori/AdjMulSelf.lean#L14-L16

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

theorem UpperTheory.V.Ws.Pp.IsUp_mul {X Y : M4 R} (hX : IsUp X) (hY : IsUp Y) : IsUp (X * Y) := by sorry
