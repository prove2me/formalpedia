-- Prove2me | Theorems.hex_67.hex_1e.Thm_UpperTheory_Gal_KunnethLefschetz_geomPb_holds
-- name    : UpperTheory.Gal.KunnethLefschetz.geomPb_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:39:44.917691+00:00
-- url     : https://prove2.me/theorems/671e656a-e17c-5d63-988b-81e48ba2f7af
-- title:
--   Kunneth Lefschetz: geom Pb holds
-- statement:
--   The Kunneth Lefschetz construction uses the geom Pb holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/ProjectiveBaseChange/PGeomPb.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/ProjectiveBaseChange/PGeomPb.lean#L15-L21

import Definitions.hex_e9.hex_d8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_ProjectiveBaseChange_AdicTopOf
import Definitions.hex_80.hex_1c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_ProjectiveBaseChange_PGeomPb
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

theorem UpperTheory.Gal.KunnethLefschetz.geomPb_holds :
    UpperTheory.Gal.KunnethLefschetz.GeomPb := by sorry
