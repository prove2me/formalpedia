-- Prove2me | Theorems.hex_75.hex_ff.Thm_LateralTheory_KummerTheory_LHCut_sec_sub
-- name    : LateralTheory.KummerTheory.LHCut.sec_sub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:28:09.626616+00:00
-- url     : https://prove2.me/theorems/75ffc70a-9d07-46d6-b0d2-b703a8b8a7b3
-- title:
--   LHCut: sec sub
-- statement:
--   The LHCut construction uses the sec sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ConeCxPf.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ConeCxPf.lean#L14-L21

import Definitions.hex_9a.hex_cf.Def_Development_EtaleCohomology_KummerTheory_FinalTheorems
import Definitions.hex_18.hex_71.Def_Development_EtaleCohomology_KummerTheory_ConeCxPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.LHCut

theorem LateralTheory.KummerTheory.LHCut.sec_sub {Λ : Type} [CommRing Λ] {F : Shv Λ} (hF : IsZero F) (U : Scheme.{0}) : Subsingleton (Sec F U) := by sorry
