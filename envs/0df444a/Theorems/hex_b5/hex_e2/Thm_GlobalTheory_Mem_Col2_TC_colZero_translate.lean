-- Prove2me | Theorems.hex_b5.hex_e2.Thm_GlobalTheory_Mem_Col2_TC_colZero_translate
-- name    : GlobalTheory.Mem.Col2.TC.colZero_translate
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:07:16.743902+00:00
-- url     : https://prove2.me/theorems/b5e253b3-c85a-5da5-b1a7-b8e6b19883ec
-- title:
--   TC: col Zero translate
-- statement:
--   The TC construction uses the col Zero translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/StepZeroTwistReferenceTupleEqId.lean#L381-L393
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/StepZeroTwistReferenceTupleEqId.lean#L381-L393

import Mathlib
import Definitions.hex_2c.hex_16.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EventuallyCongOne
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_0d.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AbsNormEqOfSplit
import Definitions.hex_2e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevOkTwists
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_b3.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryDiagonalBasePointLevelPrime
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_b7.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StepZeroTwistReferenceTupleEqId
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.TopStep Matrix
open Formalism.L2.Theta GlobalTheory.Mem.Th Filter Topology
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC
open GlobalTheory.Mem.ColAd GlobalTheory.Mem.Chr
open GlobalTheory.Mem.Col2.ColIn (zero_succ_ne)
attribute [local instance] starE
variable {B : Base} {X : PreX B.toPre} (I : TC B X)
variable {I}
variable (h : I.Ok) (l : I.Laws) (Z : Later B (I.cols l)) {θ : InfF (I.rec7 l Z)} (hθ : IsInfFam θ)

theorem GlobalTheory.Mem.Col2.TC.colZero_translate (u : B.Word) {x₀ : GL (Fin (B.R.N 0)) (AfE B.host.F B.host.E)} (hx : x₀ ∈ UAd B.sp.cm _) :
    ∃ k : Formalism.L2.Theta.GA (I.rec7 l Z) ((I.rec7 l Z).sp.X 0), finX l Z (Nat.zero_le _) k = x₀ ∧ infX l Z θ (Nat.zero_le _) k = 1 ∧
      ∀ (φ : Z.W.Mu u) (g : Formalism.L2.Theta.GA (I.rec7 l Z) ((I.rec7 l Z).sp.X 0))
        (p : ChPt (Pr := B.primes X) (R := B.R) I.sel (I.tup I.mu0) u 0), Near 0 (finX l Z (Nat.zero_le _) g * x₀) p →
        (colZero h l Z hθ u φ).1 (g * k) =
          valL (I.stp u I.mu0 0) B.fields.emb B.embLL _ (I.ptAt u I.mu0 (zero_succ_ne B.R) (l.idx0 I.mu0).some p) (src l Z u φ)
            (frL _ (infX l Z θ (Nat.zero_le _) g) (fr0 B.fields.emb B.embLL (B.R.N 0))) := by sorry
