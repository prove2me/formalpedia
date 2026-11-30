-- Prove2me | Theorems.hex_6c.hex_a9.Thm_LateralTheory_KummerTheory_TwSecPfGamma_sepClosed_of_equiv
-- name    : LateralTheory.KummerTheory.TwSecPfGamma.sepClosed_of_equiv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:22:55.389222+00:00
-- url     : https://prove2.me/theorems/6ca94df1-986a-5876-8af4-b4bc0500ed2d
-- title:
--   Tw Sec Pf Gamma: sep Closed of equiv
-- statement:
--   The Tw Sec Pf Gamma construction uses the sep Closed of equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/TwSecPfGamma.lean#L41-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/TwSecPfGamma.lean#L41-L51

import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_48.hex_de.Def_Development_EtaleCohomology_KummerTheory_TwSecPfGamma
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC Polynomial
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.TwSecPfGamma

theorem LateralTheory.KummerTheory.TwSecPfGamma.sepClosed_of_equiv {K L : Type} [Field K] [Field L] (e : K ≃+* L) [IsSepClosed K] : IsSepClosed L := by sorry
