-- Prove2me | Theorems.hex_a5.hex_1d.Thm_LateralTheory_KummerTheory_InsepPf_Insep_of
-- name    : LateralTheory.KummerTheory.InsepPf.Insep_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:20:59.146251+00:00
-- url     : https://prove2.me/theorems/a51d9d11-cf02-5a92-9acf-4c4e393fc2e0
-- title:
--   Insep Pf: Insep of
-- statement:
--   The Insep Pf construction uses the Insep of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/InsepPf.lean#L97-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/InsepPf.lean#L97-L110

import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_51.hex_d5.Def_Development_EtaleCohomology_KummerTheory_InsepPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped TensorProduct
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.InsepPf

theorem LateralTheory.KummerTheory.InsepPf.Insep_of (hSH : SHInsep) (hTw : TwSec) : Insep := by sorry
