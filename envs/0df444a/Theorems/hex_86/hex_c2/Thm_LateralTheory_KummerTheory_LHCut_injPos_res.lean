-- Prove2me | Theorems.hex_86.hex_c2.Thm_LateralTheory_KummerTheory_LHCut_injPos_res
-- name    : LateralTheory.KummerTheory.LHCut.injPos_res
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:21:25.027151+00:00
-- url     : https://prove2.me/theorems/86c2deb2-eafb-5eb4-92bb-b0c0a47fcce6
-- title:
--   LHCut: inj Pos res
-- statement:
--   The LHCut construction uses the inj Pos res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/FinalTheorems.lean#L155-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/FinalTheorems.lean#L155-L157

import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_9a.hex_cf.Def_Development_EtaleCohomology_KummerTheory_FinalTheorems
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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.LHCut

theorem LateralTheory.KummerTheory.LHCut.injPos_res (Λ : Type) [CommRing Λ] (F : Shv Λ) : InjPos (res Λ F) := by sorry
