-- Prove2me | Theorems.hex_93.hex_69.Thm_UpperTheory_Gal_productCup_of_system_yCmpT_of
-- name    : UpperTheory.Gal.productCup_of_system.yCmpT_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T02:07:32.514456+00:00
-- url     : https://prove2.me/theorems/9369d68e-94b7-5589-a02c-1b64b701ee3e
-- title:
--   product Cup of system: y Cmp T of
-- statement:
--   The product Cup of system construction uses the y Cmp T of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PYCmpT.lean#L277-L280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PYCmpT.lean#L277-L280

import Mathlib
import Definitions.hex_11.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ResidueOfTraceIsFiberSum
import Definitions.hex_7e.hex_17.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PYCmpT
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

theorem UpperTheory.Gal.productCup_of_system.yCmpT_of :
    YXi → YCols → YKE → PtT → CechKoszulSystemBoundaryCriterion → SysBasic → SysOk → KoszulBoundaryOfComponentMemIdeal → RS → LocMax → FixZ → ValBasic → RYBasic → DtBasic → OmLoc → YCmpT := by sorry
