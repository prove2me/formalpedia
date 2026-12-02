-- Prove2me | Theorems.hex_aa.hex_08.Thm_UpperTheory_Gal_KunnethLefschetz_perm_holds
-- name    : UpperTheory.Gal.KunnethLefschetz.perm_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:39:48.230455+00:00
-- url     : https://prove2.me/theorems/aa085e9d-b7ba-5420-9b2f-102432c6e173
-- title:
--   Kunneth Lefschetz: perm holds
-- statement:
--   The Kunneth Lefschetz construction uses the perm holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/ProjectiveBaseChange/PullbackComp.lean#L23-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/ProjectiveBaseChange/PullbackComp.lean#L23-L43

import Definitions.hex_e9.hex_d8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_ProjectiveBaseChange_AdicTopOf
import Definitions.hex_85.hex_a0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_ProjectiveBaseChange_PullbackComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.EtaleTrace CrystallineSemistableComparison ReciprocityTheory.ChartRestriction.G.Geo.Tor UpperTheory.Gal.KunnethLefschetz
open scoped TensorProduct DirectSum

theorem UpperTheory.Gal.KunnethLefschetz.perm_holds :
    UpperTheory.Gal.KunnethLefschetz.Perm := by sorry
