-- Prove2me | Theorems.hex_6e.hex_21.Thm_UpperTheory_Gal_Schur_vdmSplit_of
-- name    : UpperTheory.Gal.Schur.vdmSplit_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:13:00.045655+00:00
-- url     : https://prove2.me/theorems/6e218b9b-ad6a-5cd9-b47e-1df3d0a27772
-- title:
--   Schur: vdm Split of
-- statement:
--   The Schur construction uses the vdm Split of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SchurDeterminants/PVdmSplit.lean#L6-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SchurDeterminants/PVdmSplit.lean#L6-L22

import Mathlib
import Definitions.hex_90.hex_5c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SchurDeterminants_PairSplit
import Definitions.hex_fa.hex_d7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SchurDeterminants_PVdmSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset MvPolynomial UpperTheory.Gal.Schur

theorem UpperTheory.Gal.Schur.vdmSplit_of :
    PairSplit → VdmSplit := by sorry
