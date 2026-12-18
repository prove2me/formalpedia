-- Prove2me | Theorems.hex_87.hex_8b.Thm_UpperTheory_Gal_productCup_of_system_sysOk_of
-- name    : UpperTheory.Gal.productCup_of_system.sysOk_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T01:32:16.908598+00:00
-- url     : https://prove2.me/theorems/878b16e0-4e4e-5cd3-806f-b3db77678980
-- title:
--   product Cup of system: sys Ok of
-- statement:
--   The product Cup of system construction uses the sys Ok of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PSysOk.lean#L128-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PSysOk.lean#L128-L181

import Mathlib
import Definitions.hex_62.hex_57.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_LiftFactorization
import Definitions.hex_69.hex_38.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PSysOk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KaehlerDifferential GlobalTheory.CechDR GlobalTheory.PD GlobalTheory.WH GlobalTheory.W1 UpperTheory.Gal.productCup_of_system
open scoped TensorProduct

theorem UpperTheory.Gal.productCup_of_system.sysOk_of :
    WdUni → SysOk := by sorry
