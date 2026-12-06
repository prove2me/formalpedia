-- Prove2me | Theorems.hex_aa.hex_67.Thm_GlobalTheory_JetBlock_normSq_eq
-- name    : GlobalTheory.JetBlock.normSq_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T23:12:23.261657+00:00
-- url     : https://prove2.me/theorems/aa676d97-6ed2-5339-a44f-862e4383a6c5
-- title:
--   Jet Block: norm Sq eq
-- statement:
--   The Jet Block construction uses the norm Sq eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormFockLSqLe.lean#L71-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormFockLSqLe.lean#L71-L77

import Mathlib
import Definitions.hex_73.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PaddedWittNormSquare
import Definitions.hex_37.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnInclusionRenaming
import Definitions.hex_6f.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOfUnitCoord
import Definitions.hex_7d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsMulOfApprox
import Definitions.hex_59.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormLeOfCoord
import Definitions.hex_42.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualWeylEqSpanColProd
import Definitions.hex_74.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExtremalRowWeight
import Definitions.hex_9f.hex_ea.Def_Formalism_ThetaSupremumBounds_LiftOperatorBoundOfFockJet
import Definitions.hex_c5.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockSubstLe
import Definitions.hex_a4.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormFockLSqLe
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_66.hex_b9.Thm_GlobalTheory_LvT_PtNorm_eN_eq
import Theorems.hex_37.hex_ec.Thm_GlobalTheory_LvT_PtNorm_eN_pos
import Theorems.hex_eb.hex_75.Thm_GlobalTheory_LvT_PtNorm_fockF_eq
import Theorems.hex_5e.hex_ff.Thm_GlobalTheory_LvT_PtNorm_fockL_nonneg
import Theorems.hex_9b.hex_8a.Thm_GlobalTheory_LvT_PtNorm_gram_dot
import Theorems.hex_73.hex_34.Thm_GlobalTheory_LvT_PtNorm_gram_psd
import Theorems.hex_8e.hex_ab.Thm_GlobalTheory_LvT_PtNorm_gram_sub_psd
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LvT_PtNorm_psd_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Ker
open Formalism.REAL (fockF)
open GlobalTheory.SubstMem (padRows)
open GlobalTheory.IndefiniteRowSideFullHecke.SubstitutionAdjoint (substAdj sharp ptTable)
open GlobalTheory.IndefiniteRowSideFullHecke.PaddedWittNormSquare
open GlobalTheory.LvT.PtNorm (eN eN_pos eN_eq fockF_eq fockL_nonneg gram gram_dot gram_psd gram_sub_psd psd_prod)
open GlobalTheory.JetPoint (expL expR)
open scoped Matrix ComplexOrder ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.JetBlock
variable {ι : Type} [Fintype ι] {a b : ℕ}

theorem GlobalTheory.JetBlock.normSq_eq {n : ℕ} (lam : ι → DomWeight n) (v : VV ℂ lam) :
    normSq lam v = (fockL (v : Pol ℂ ι n) (v : Pol ℂ ι n)).re / ∏ τ, eN (lam τ) := by sorry
