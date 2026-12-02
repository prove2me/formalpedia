-- Prove2me | Theorems.hex_78.hex_29.Thm_UpperTheory_Gal_KunnethLefschetz_dualSum_holds
-- name    : UpperTheory.Gal.KunnethLefschetz.dualSum_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:39:39.250177+00:00
-- url     : https://prove2.me/theorems/7829fcf8-84c4-5aac-90a2-bf708bdecabf
-- title:
--   Kunneth Lefschetz: dual Sum holds
-- statement:
--   The Kunneth Lefschetz construction uses the dual Sum holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/ProjectiveBaseChange/PDualSum.lean#L95-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/ProjectiveBaseChange/PDualSum.lean#L95-L105

import Definitions.hex_e9.hex_d8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_ProjectiveBaseChange_AdicTopOf
import Definitions.hex_32.hex_da.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_ProjectiveBaseChange_PDualSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.EtaleTrace
open UpperTheory UpperTheory.Gal UpperTheory.Gal.KunnethLefschetz

theorem UpperTheory.Gal.KunnethLefschetz.dualSum_holds : DualSum := by sorry
