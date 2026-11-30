-- Prove2me | Theorems.hex_94.hex_57.Thm_P2M_LateralTheory_KummerTheory_ExIsoPf_d_zero_of__6e8f0facd7c5
-- name    : P2M_LateralTheory_KummerTheory_ExIsoPf_d_zero_of__6e8f0facd7c5
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:34:09.848126+00:00
-- url     : https://prove2.me/theorems/9457a864-a740-5194-95e6-7b2b4609aa0b
-- title:
--   P2 M Lateral Theory Kummer Theory Ex Iso Pf d zero of  6e8f0facd7c5: P2 M Lateral Theory Kummer Theory Ex Iso Pf d zero of  6e8f0facd7c5
-- statement:
--   The P2 M Lateral Theory Kummer Theory Ex Iso Pf d zero of  6e8f0facd7c5 construction uses the P2 M Lateral Theory Kummer Theory Ex Iso Pf d zero of  6e8f0facd7c5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ExIsoPf.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ExIsoPf.lean#L15-L17

import Definitions.hex_9c.hex_e6.Def_Development_EtaleCohomology_KummerTheory_LHCutGlue
import Definitions.hex_a4.hex_29.Def_Development_EtaleCohomology_KummerTheory_ExIsoPf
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
open LateralTheory.KummerTheory LateralTheory.KummerTheory.LHCut
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.ExIsoPf
variable {Λ : Type} [CommRing Λ]

theorem P2M_LateralTheory_KummerTheory_ExIsoPf_d_zero_of__6e8f0facd7c5 {F : Cx Λ} {Y : Scheme.{0}} {n m : ℤ} (h : m = n + 1) (a : Sec (F.X n) Y)
    (ha : Sec.map (F.d n m) a = 0) : Sec.map (F.d n (n + 1)) a = 0 := by sorry

alias «LateralTheory».«KummerTheory».«ExIsoPf».«d_zero_of'» := P2M_LateralTheory_KummerTheory_ExIsoPf_d_zero_of__6e8f0facd7c5
