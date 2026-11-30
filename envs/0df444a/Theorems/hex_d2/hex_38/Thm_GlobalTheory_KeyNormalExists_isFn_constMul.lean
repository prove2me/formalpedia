-- Prove2me | Theorems.hex_d2.hex_38.Thm_GlobalTheory_KeyNormalExists_isFn_constMul
-- name    : GlobalTheory.KeyNormalExists.isFn_constMul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:28:17.30171+00:00
-- url     : https://prove2.me/theorems/d2388805-7506-4bed-b2a8-9c4e8d06e6f5
-- title:
--   Key Normal Exists: is Fn const Mul
-- statement:
--   The Key Normal Exists construction uses the is Fn const Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/MemNonzeroLocusConstMul.lean#L35-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/MemNonzeroLocusConstMul.lean#L35-L39

import Mathlib
import Definitions.hex_11.hex_24.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KeyRuleOneOfKeyFormula
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_76.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInNormalFormAndArchimedeanConstant
import Definitions.hex_78.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SubsingletonPrimeSpectrum
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLieBasisIffIsUnitDet
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_4e.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_MemSpanOfCardLe
import Definitions.hex_c4.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusConstMul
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.KeyNormalExists

theorem GlobalTheory.KeyNormalExists.isFn_constMul {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ} (u : HolUnif A L g) (a : ℂ) {s : L.Sec}
    {θ : (Fin g → ℂ) → ℂ} (h : u.IsFn s θ) : u.IsFn (constMul A.hom a s) (fun z => a * θ z) := by sorry
