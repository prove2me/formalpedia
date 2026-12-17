-- Prove2me | Theorems.hex_c8.hex_b1.Thm_UpperTheory_Gal_FixZ_cxFinOf_of
-- name    : UpperTheory.Gal.FixZ.cxFinOf_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:22:36.538187+00:00
-- url     : https://prove2.me/theorems/c8b156a6-7c04-56d2-9221-fc2f586f8d7d
-- title:
--   Fix Z: cx Fin Of of
-- statement:
--   The Fix Z construction uses the cx Fin Of of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IsogenyEtaleTranslation/PCxFinOf.lean#L157-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IsogenyEtaleTranslation/PCxFinOf.lean#L157-L213

import Mathlib
import Definitions.hex_4f.hex_9e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IsogenyEtaleTranslation_EtCancel
import Definitions.hex_e3.hex_3d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PEigSame
import Definitions.hex_a5.hex_f7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IsogenyEtaleTranslation_PCxFinOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKGeo
open scoped Matrix TensorProduct Classical
open UpperTheory.Gal.FixZ.ComplexFinitenessOfFixed

theorem UpperTheory.Gal.FixZ.cxFinOf_of : UpperTheory.Gal.FixZ.CxFinOf := by sorry
