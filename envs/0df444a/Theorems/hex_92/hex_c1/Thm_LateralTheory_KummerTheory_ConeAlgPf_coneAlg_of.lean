-- Prove2me | Theorems.hex_92.hex_c1.Thm_LateralTheory_KummerTheory_ConeAlgPf_coneAlg_of
-- name    : LateralTheory.KummerTheory.ConeAlgPf.coneAlg_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:27:05.630323+00:00
-- url     : https://prove2.me/theorems/92c1534e-1ad9-5884-8719-c9782dac6f49
-- title:
--   Cone Alg Pf: cone Alg of
-- statement:
--   The Cone Alg Pf construction uses the cone Alg of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ConeAlgPf.lean#L122-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ConeAlgPf.lean#L122-L151

import Definitions.hex_9a.hex_cf.Def_Development_EtaleCohomology_KummerTheory_FinalTheorems
import Definitions.hex_a3.hex_52.Def_Development_EtaleCohomology_KummerTheory_ConeAlgPf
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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.ConeAlgPf
open LateralTheory.KummerTheory.LHCut
variable {Λ : Type} [CommRing Λ]

theorem LateralTheory.KummerTheory.ConeAlgPf.coneAlg_of : ConeAlg := by sorry
