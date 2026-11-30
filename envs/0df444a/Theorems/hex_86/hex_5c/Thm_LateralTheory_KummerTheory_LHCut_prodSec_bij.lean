-- Prove2me | Theorems.hex_86.hex_5c.Thm_LateralTheory_KummerTheory_LHCut_prodSec_bij
-- name    : LateralTheory.KummerTheory.LHCut.prodSec_bij
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:28:36.180994+00:00
-- url     : https://prove2.me/theorems/865cb4af-7049-52bc-94d2-4a86dd25a53f
-- title:
--   LHCut: prod Sec bij
-- statement:
--   The LHCut construction uses the prod Sec bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ConeObjPf.lean#L21-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ConeObjPf.lean#L21-L34

import Definitions.hex_9a.hex_cf.Def_Development_EtaleCohomology_KummerTheory_FinalTheorems
import Definitions.hex_98.hex_2a.Def_Development_EtaleCohomology_KummerTheory_ConeObjPf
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

theorem LateralTheory.KummerTheory.LHCut.prodSec_bij {Λ : Type} [CommRing Λ] {S : Scheme.{0}} {ι : Type 1} (G : ι → SlShv Λ S) (U : Over S) :
    Function.Bijective (prodSec G U) := by sorry
