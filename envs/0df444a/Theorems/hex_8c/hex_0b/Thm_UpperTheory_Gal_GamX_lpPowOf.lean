-- Prove2me | Theorems.hex_8c.hex_0b.Thm_UpperTheory_Gal_GamX_lpPowOf
-- name    : UpperTheory.Gal.GamX.lpPowOf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T02:04:47.485793+00:00
-- url     : https://prove2.me/theorems/8c0b23c3-fdd7-5fe9-b11f-ea0c84d1600e
-- title:
--   Gam X: lp Pow Of
-- statement:
--   The Gam X construction uses the lp Pow Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/MixedUnlinkedExponents/LpPowOf.lean#L82-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/MixedUnlinkedExponents/LpPowOf.lean#L82-L93

import Definitions.hex_7b.hex_26.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_MixedUnlinkedExponents_ValsExtOf
import Definitions.hex_6c.hex_aa.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_MixedUnlinkedExponents_LpPowOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open UpperTheory UpperTheory.Gal UpperTheory.Gal.GamX

theorem UpperTheory.Gal.GamX.lpPowOf : LpPowOf := by sorry
