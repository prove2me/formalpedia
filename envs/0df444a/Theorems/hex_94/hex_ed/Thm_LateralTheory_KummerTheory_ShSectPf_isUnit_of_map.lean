-- Prove2me | Theorems.hex_94.hex_ed.Thm_LateralTheory_KummerTheory_ShSectPf_isUnit_of_map
-- name    : LateralTheory.KummerTheory.ShSectPf.isUnit_of_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:41:40.465638+00:00
-- url     : https://prove2.me/theorems/94ed301c-3fd8-57c8-b3de-80a5770649a1
-- title:
--   Sh Sect Pf: is Unit of map
-- statement:
--   The Sh Sect Pf construction uses the is Unit of map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ShSectPf.lean#L7-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ShSectPf.lean#L7-L11

import Definitions.hex_f3.hex_d4.Def_Development_EtaleCohomology_KummerTheory_SecSHPf
import Definitions.hex_14.hex_61.Def_Development_EtaleCohomology_KummerTheory_ShSectPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial IsLocalRing CategoryTheory AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.ShSectPf

theorem LateralTheory.KummerTheory.ShSectPf.isUnit_of_map {A K : Type} [CommRing A] [IsLocalRing A] [Field K] (φ : A →+* K)
    (hφ : ∀ a ∈ maximalIdeal A, φ a = 0) {a : A} (h : IsUnit (φ a)) : IsUnit a := by sorry
