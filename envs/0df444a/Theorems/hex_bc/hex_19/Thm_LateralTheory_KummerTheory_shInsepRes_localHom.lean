-- Prove2me | Theorems.hex_bc.hex_19.Thm_LateralTheory_KummerTheory_shInsepRes_localHom
-- name    : LateralTheory.KummerTheory.shInsepRes_localHom
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:27:04.349048+00:00
-- url     : https://prove2.me/theorems/bc194d1e-dc73-58ed-a2db-de69ae719ee5
-- title:
--   Kummer Theory: sh Insep Res local Hom
-- statement:
--   The Kummer Theory construction uses the sh Insep Res local Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/SHInsepResPf.lean#L37-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/SHInsepResPf.lean#L37-L45

import Definitions.hex_3c.hex_88.Def_Development_EtaleCohomology_KummerTheory_SHInsepPf
import Definitions.hex_b9.hex_7e.Def_Development_EtaleCohomology_KummerTheory_SHInsepResPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Polynomial
open LateralTheory LateralTheory.KummerTheory
variable (κ K A : Type) [Field κ] [Field K] [Algebra κ K] [IsPurelyInseparable κ K] [CommRing A]
  [Algebra κ A]

theorem LateralTheory.KummerTheory.shInsepRes_localHom [Nontrivial (A ⊗[κ] K)] : IsLocalHom (algebraMap A (A ⊗[κ] K)) := by sorry
