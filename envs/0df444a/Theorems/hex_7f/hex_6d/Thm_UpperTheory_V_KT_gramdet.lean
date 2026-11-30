-- Prove2me | Theorems.hex_7f.hex_6d.Thm_UpperTheory_V_KT_gramdet
-- name    : UpperTheory.V.KT.gramdet
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:21:37.489517+00:00
-- url     : https://prove2.me/theorems/7f6d70c3-25ec-4087-82de-cc94d3935f35
-- title:
--   KT: gramdet
-- statement:
--   The KT construction uses the gramdet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/Gramdet.lean#L49-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/Gramdet.lean#L49-L100

import Definitions.hex_01.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_SmulNeZeroLat
import Definitions.hex_d2.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Blockdet
import Definitions.hex_86.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Gramdet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix UpperTheory.V UpperTheory.V.KT
open scoped ComplexOrder

theorem UpperTheory.V.KT.gramdet :
    ∀ (L : Type) [Field L] [NumberField L] [IsTotallyComplex L] (N : ℕ) (h : HS L N),
    2 ^ dd L N * (gram h).det = (absD L : ℝ) ^ N * (∏ w, (mat h w).det.re) ^ 2 := by sorry
