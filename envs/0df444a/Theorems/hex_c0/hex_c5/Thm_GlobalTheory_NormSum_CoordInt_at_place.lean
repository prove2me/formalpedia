-- Prove2me | Theorems.hex_c0.hex_c5.Thm_GlobalTheory_NormSum_CoordInt_at_place
-- name    : GlobalTheory.NormSum.CoordInt.at_place
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:02:14.970109+00:00
-- url     : https://prove2.me/theorems/c0c5c6ae-b521-5f16-84b3-f335d2850140
-- title:
--   Coord Int: at place
-- statement:
--   The Coord Int construction uses the at place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/CuspidalUnitaryTwists/ExistsSmallSpherical.lean#L135-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/CuspidalUnitaryTwists/ExistsSmallSpherical.lean#L135-L174

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_cf.hex_93.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_IntegralLeaf_LeafINTFree
import Definitions.hex_34.hex_b9.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_ArchimedeanLeaf_LeafARCHFree
import Definitions.hex_2f.hex_98.Def_Formalism_PairingDivisors_PairingDivisorProofs_Height
import Definitions.hex_7c.hex_12.Def_Development_AbelianVarietyTheory_Definitions_Foundations_TupleConstantsNeZero
import Definitions.hex_71.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormLeOneOfValuationLeOne
import Definitions.hex_f1.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitaryClassRepTrivialAtCm
import Definitions.hex_f5.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPairSpherical
import Definitions.hex_75.hex_6a.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ExistsPairPoint
import Definitions.hex_aa.hex_37.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ExistsSmallSpherical
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open GlobalTheory GlobalTheory.NormSum
open Formalism.DivisionValues (vw conjPl)
open Formalism.PairingDivisionLocalBalance (Pl wt)
variable {K : Type} [Field K] [NumberField K] [StarRing K] {S : Finset ℕ} {del : ℕ → ℝ} {b : ℝ}

theorem GlobalTheory.NormSum.CoordInt.at_place {D : D7} {N Q : ℕ} {B : ℝ} (hE : Exponents S del b) (h : CoordInt D N B Q del) (σ : K →+* ℂ)
    {p : ℕ} (hp : p.Prime) (w : Pl K) (hw : (p : 𝓞 K) ∈ w.asIdeal) {δ t0 : ℂ} {Q' : ℕ}
    (hQ : padicValNat p Q' ≤ padicValNat p Q) (P : Pair D ⊤ δ t0 Q') (hP : P.Small N B) (g : GA D P.d) :
    -wt S del w ≤ (vw w ((1 : K) / (gam D P.J g : K)) : ℝ) ∧
      (IntegralOver D p g → ∀ T (x : K), σ x = P.coord g T ∨ σ x = (starRingEnd ℂ) (P.coord g T) →
        -wt S del w ≤ (vw w x : ℝ) ∧ -wt S del w ≤ (vw (conjPl w) x : ℝ)) := by sorry
