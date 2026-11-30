-- Prove2me | Theorems.hex_d0.hex_c3.Thm_LateralTheory_KummerTheory_RedKerPf_kill
-- name    : LateralTheory.KummerTheory.RedKerPf.kill
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:33:58.465142+00:00
-- url     : https://prove2.me/theorems/d0c39c87-8f1e-4eb5-8909-3eca51e59a77
-- title:
--   Red Ker Pf: kill
-- statement:
--   The Red Ker Pf construction uses the kill property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/RedKerPf.lean#L40-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/RedKerPf.lean#L40-L40

import Definitions.hex_2b.hex_b2.Def_Development_EtaleCohomology_KummerTheory_BockCut
import Definitions.hex_ab.hex_f3.Def_Development_EtaleCohomology_KummerTheory_RedKerPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.RedKerPf
open LateralTheory.KummerTheory.BockCut

theorem LateralTheory.KummerTheory.RedKerPf.kill {q : ℕ} {i : ℤ} {U : Scheme.{0}} (x : Sec (TZ q i) U) : q • x = 0 := by sorry
