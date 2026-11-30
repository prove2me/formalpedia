-- Prove2me | Theorems.hex_c8.hex_5a.Thm_UpperTheory_Gal_crystallineComparison_admissibleExact_of_dualInvariantExact
-- name    : UpperTheory.Gal.crystallineComparison.admissibleExact_of_dualInvariantExact
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:24:42.152772+00:00
-- url     : https://prove2.me/theorems/c85aeb96-a52d-56c0-a2a2-cecbb802cb0f
-- title:
--   crystalline Comparison: admissible Exact of dual Invariant Exact
-- statement:
--   The crystalline Comparison construction uses the admissible Exact of dual Invariant Exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/PAdmExact.lean#L35-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/PAdmExact.lean#L35-L72

import Mathlib
import Definitions.hex_e0.hex_52.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_DinvExact
import Definitions.hex_72.hex_53.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_PAdmExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Module
open UpperTheory.Gal.crystallineComparison

theorem UpperTheory.Gal.crystallineComparison.admissibleExact_of_dualInvariantExact :
    DinvExact → AdmExact := by sorry
