-- Prove2me | Theorems.hex_4a.hex_0a.Thm_UpperTheory_Gal_KunnethLefschetz_sumCl_holds
-- name    : UpperTheory.Gal.KunnethLefschetz.sumCl_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:40:09.92009+00:00
-- url     : https://prove2.me/theorems/4a0abb87-2a29-5c8c-9e72-5fb75dd391d1
-- title:
--   Kunneth Lefschetz: sum Cl holds
-- statement:
--   The Kunneth Lefschetz construction uses the sum Cl holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/ProjectiveBaseChange/PSumCl.lean#L7-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/ProjectiveBaseChange/PSumCl.lean#L7-L27

import Definitions.hex_e9.hex_d8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_ProjectiveBaseChange_AdicTopOf
import Definitions.hex_49.hex_90.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_ProjectiveBaseChange_PSumCl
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

theorem UpperTheory.Gal.KunnethLefschetz.sumCl_holds :
    UpperTheory.Gal.KunnethLefschetz.SumCl := by sorry
