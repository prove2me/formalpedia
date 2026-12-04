-- Prove2me | Theorems.hex_94.hex_95.Thm_UpperTheory_V_Ws_Pp_isUp_iff
-- name    : UpperTheory.V.Ws.Pp.isUp_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:30:43.020742+00:00
-- url     : https://prove2.me/theorems/9495ddef-44dd-58ff-80bb-735f5f153c95
-- title:
--   Pp: is Up iff
-- statement:
--   The Pp construction uses the is Up iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/SymplecticIwahori/AdjMulSelf.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/SymplecticIwahori/AdjMulSelf.lean#L10-L12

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

theorem UpperTheory.V.Ws.Pp.isUp_iff (X : M4 R) : IsUp X ↔ X.BlockTriangular id := by sorry
