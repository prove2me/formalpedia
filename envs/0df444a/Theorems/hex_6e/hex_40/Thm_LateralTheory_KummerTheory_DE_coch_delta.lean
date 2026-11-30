-- Prove2me | Theorems.hex_6e.hex_40.Thm_LateralTheory_KummerTheory_DE_coch_delta
-- name    : LateralTheory.KummerTheory.DE.coch_delta
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:28:38.756479+00:00
-- url     : https://prove2.me/theorems/6e40b633-fdd2-5a6e-bd12-6fad7adfd720
-- title:
--   DE: coch delta
-- statement:
--   The DE construction uses the coch delta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/DictExistPf.lean#L55-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/DictExistPf.lean#L55-L75

import Definitions.hex_1b.hex_f6.Def_Development_EtaleCohomology_KummerTheory_DictPf
import Definitions.hex_26.hex_9f.Def_Development_EtaleCohomology_KummerTheory_CupAWCutEv
import Definitions.hex_2a.hex_93.Def_Development_EtaleCohomology_KummerTheory_DictExistPf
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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.DE
variable {R : Type} [CommRing R] {I : Cx R} {X : Scheme.{0}} {n : ℤ}

theorem LateralTheory.KummerTheory.DE.coch_delta (a : Sec (I.X n) X) (ha : Sec.map (I.d n (n + 1)) a = 0) : δ n (n + 1) (coch a) = 0 := by sorry
