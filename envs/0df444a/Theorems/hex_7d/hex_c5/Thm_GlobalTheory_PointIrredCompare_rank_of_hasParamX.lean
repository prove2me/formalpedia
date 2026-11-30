-- Prove2me | Theorems.hex_7d.hex_c5.Thm_GlobalTheory_PointIrredCompare_rank_of_hasParamX
-- name    : GlobalTheory.PointIrredCompare.rank_of_hasParamX
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T03:27:33.279049+00:00
-- url     : https://prove2.me/theorems/7dc50ab2-9c91-4c76-aad9-462c7cb4043a
-- title:
--   Point Irred Compare: rank of has Param X
-- statement:
--   The Point Irred Compare construction uses the rank of has Param X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ForallFieldIffForallSubgroup.lean#L83-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ForallFieldIffForallSubgroup.lean#L83-L96

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_b7.hex_86.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_ReductionClauses
import Definitions.hex_01.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ForallFieldIffForallSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PointIrredCompare
open Formalism.BasicNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
open GlobalTheory.IndefiniteRowSideFullHecke.ReductionClauses
open scoped Pointwise
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)

theorem GlobalTheory.PointIrredCompare.rank_of_hasParamX {i : N.Loc} {x : N.X i} {Sig : List (Part A.CG)} (h : HasParamX N A i x Sig) :
    (∀ p ∈ Sig, 1 ≤ p.a ∧ 1 ≤ p.d) ∧ rankIso N A Sig = R.r := by sorry
