-- Prove2me | Theorems.hex_d4.hex_d1.Thm_GlobalTheory_SpecialSmall_at_one
-- name    : GlobalTheory.SpecialSmall.at_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:04:09.472748+00:00
-- url     : https://prove2.me/theorems/d4d17e63-9127-55df-9e2b-1699209de3ad
-- title:
--   Special Small: at one
-- statement:
--   The Special Small construction uses the at one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpecialPrimesSmallAlongFamily.lean#L116-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpecialPrimesSmallAlongFamily.lean#L116-L236

import Definitions.hex_ca.hex_39.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoAndThreeForFamily
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_32.hex_ef.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallFacts
import Definitions.hex_e5.hex_a3.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JointConditionTameBound
import Definitions.hex_80.hex_ca.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CrysOnCond
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_44.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseSizes
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Definitions.hex_6a.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpecialPrimesSmallAlongFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.SpecialSmall
open Filter Real Formalism.MainNotions.TwistedPlaces

theorem GlobalTheory.SpecialSmall.at_one {D : D7} (L : SizeData₂ D) (P : ParameterChoice' D L) (hS : SizesAt L) (C : ℝ) (hC : 1 ≤ C)
    (h3 : 3 ≤ L.sc.x) (h16 : max 16 C ≤ L.sc.x ^ L.sc.eps) (h60 : 60 ≤ L.sc.x ^ (L.sc.ez / 5))
    (hbig : 4 * 2 ^ C * L.sc.x ^ ((11 + |L.Ct|) * C + L.sc.eps) ≤ Real.exp (L.sc.x ^ L.sc.eps))
    (hbig2 : 32 * L.sc.x ^ (5 + L.sc.eps) ≤ Real.exp (L.sc.x ^ L.sc.eps)) :
    Small L C ∧ 8 ≤ L.sc.L ∧ 60 ≤ D.host.splitBound ∧ C ≤ L.sc.b := by sorry
