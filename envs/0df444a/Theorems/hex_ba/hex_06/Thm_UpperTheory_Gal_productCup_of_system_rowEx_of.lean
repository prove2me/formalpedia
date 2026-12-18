-- Prove2me | Theorems.hex_ba.hex_06.Thm_UpperTheory_Gal_productCup_of_system_rowEx_of
-- name    : UpperTheory.Gal.productCup_of_system.rowEx_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T02:14:43.045865+00:00
-- url     : https://prove2.me/theorems/ba06a1c9-4510-5e51-ba8c-99a0ae9c573d
-- title:
--   product Cup of system: row Ex of
-- statement:
--   The product Cup of system construction uses the row Ex of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PRowEx.lean#L235-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PRowEx.lean#L235-L250

import Mathlib
import Definitions.hex_11.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ResidueOfTraceIsFiberSum
import Definitions.hex_d3.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonomialCechComplexExact
import Definitions.hex_fa.hex_2e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PRowEx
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
set_option autoImplicit false

theorem UpperTheory.Gal.productCup_of_system.rowEx_of :
    LG → OmLoc → RYBasic → RYFT → ValBasic → WdBasic → RowEx := by sorry
