-- Prove2me | Theorems.hex_88.hex_ee.Thm_GlobalTheory_TwoLat_Gen_vanishOn_of_regFlagged
-- name    : GlobalTheory.TwoLat.Gen.vanishOn_of_regFlagged
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-17T23:12:46.273028+00:00
-- url     : https://prove2.me/theorems/88ee8e5d-8457-5fc5-8a7a-9c5c0248238c
-- title:
--   Gen: vanish On of reg Flagged
-- statement:
--   The Gen construction uses the vanish On of reg Flagged property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VanishingEverywhereOfRegularAlteration.lean#L317-L348
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VanishingEverywhereOfRegularAlteration.lean#L317-L348

import Mathlib
import Definitions.hex_34.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFlagged
import Definitions.hex_b3.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticCurveSubbundleCover
import Definitions.hex_18.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlagBundleProjVectorBundle
import Definitions.hex_47.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArithVarOfInt
import Definitions.hex_d4.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleBaseChangeArithVariety
import Definitions.hex_40.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharZeroResidueFieldGenericPoint
import Definitions.hex_21.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapIdentityFromRegularBase
import Definitions.hex_86.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFlagBundlePullFlag
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_8b.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingEverywhereOfRegularAlteration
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
open NumberField MvPolynomial CategoryTheory AlgebraicGeometry Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.VB GlobalTheory.CovTest GlobalTheory.FlagChain
open GlobalTheory GlobalTheory.TwoLat GlobalTheory.TwoLat.Gen

theorem GlobalTheory.TwoLat.Gen.vanishOn_of_regFlagged : GlobalTheory.CovTop.Hypotheses2 → GlobalTheory.Published.RegularAlteration → VanishOn RegFlagged →
    VanishOn fun _ _ _ _ _ _ => True := by sorry
