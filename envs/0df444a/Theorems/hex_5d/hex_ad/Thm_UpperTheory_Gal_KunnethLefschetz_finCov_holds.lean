-- Prove2me | Theorems.hex_5d.hex_ad.Thm_UpperTheory_Gal_KunnethLefschetz_finCov_holds
-- name    : UpperTheory.Gal.KunnethLefschetz.finCov_holds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T01:25:54.3533+00:00
-- url     : https://prove2.me/theorems/5dad4d7e-7ce2-557e-b576-d0b0a327ba2d
-- title:
--   Kunneth Lefschetz: fin Cov holds
-- statement:
--   The Kunneth Lefschetz construction uses the fin Cov holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/PFinCov.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/PFinCov.lean#L8-L13

import Definitions.hex_ff.hex_7d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_BasisOne
import Definitions.hex_32.hex_3b.Def_Development_EtaleCohomology_EtaleTrace_FinLCover
import Definitions.hex_02.hex_cf.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_PFinCov
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.EtaleTrace UpperTheory.Gal.KunnethLefschetz
open scoped TensorProduct DirectSum

theorem UpperTheory.Gal.KunnethLefschetz.finCov_holds :
    UpperTheory.Gal.KunnethLefschetz.FinCov := by sorry
