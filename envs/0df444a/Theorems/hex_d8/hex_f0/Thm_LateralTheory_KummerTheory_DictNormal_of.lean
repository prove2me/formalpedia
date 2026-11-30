-- Prove2me | Theorems.hex_d8.hex_f0.Thm_LateralTheory_KummerTheory_DictNormal_of
-- name    : LateralTheory.KummerTheory.DictNormal_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:34:00.964998+00:00
-- url     : https://prove2.me/theorems/d8f0ffc3-7988-5549-93c1-7deb7164af42
-- title:
--   Kummer Theory: Dict Normal of
-- statement:
--   The Kummer Theory construction uses the Dict Normal of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/DictNormalPf.lean#L49-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/DictNormalPf.lean#L49-L100

import Definitions.hex_e7.hex_47.Def_Development_EtaleCohomology_KummerTheory_DictPfEv
import Definitions.hex_0a.hex_48.Def_Development_EtaleCohomology_KummerTheory_DictNormalPf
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
open LateralTheory LateralTheory.KummerTheory

theorem LateralTheory.KummerTheory.DictNormal_of (hM : NrmMk) (hD : NrmDelta) : DictNormal := by sorry
