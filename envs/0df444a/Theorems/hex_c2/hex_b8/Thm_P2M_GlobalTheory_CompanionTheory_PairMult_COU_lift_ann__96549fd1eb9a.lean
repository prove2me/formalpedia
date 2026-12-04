-- Prove2me | Theorems.hex_c2.hex_b8.Thm_P2M_GlobalTheory_CompanionTheory_PairMult_COU_lift_ann__96549fd1eb9a
-- name    : P2M_GlobalTheory_CompanionTheory_PairMult_COU_lift_ann__96549fd1eb9a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:57:07.052152+00:00
-- url     : https://prove2.me/theorems/c2b82324-4321-5ec6-80af-54f458b4cf79
-- title:
--   P2 M Global Theory Companion Theory Pair Mult COU lift ann  96549fd1eb9a: P2 M Global Theory Companion Theory Pair Mult COU lift ann  96549fd1eb9a
-- statement:
--   The P2 M Global Theory Companion Theory Pair Mult COU lift ann  96549fd1eb9a construction uses the P2 M Global Theory Companion Theory Pair Mult COU lift ann  96549fd1eb9a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AnnEqZeroOfDegreeZero.lean#L326-L329
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AnnEqZeroOfDegreeZero.lean#L326-L329

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_85.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SgMulSelf
import Definitions.hex_55.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AnnEqZeroOfDegreeZero
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_9a.hex_14.Thm_GlobalTheory_CompanionTheory_RealMult_BdSqProof_cp_jacobi
import Theorems.hex_f4.hex_d3.Thm_GlobalTheory_CompanionTheory_RealMult_BdSqProof_d_sq
import Theorems.hex_a1.hex_3e.Thm_GlobalTheory_CompanionTheory_RealMult_BdSqProof_sum_cp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairMult GlobalTheory.CompanionTheory.PairMult.COU
open GlobalTheory.CompanionTheory.PairMult
open GlobalTheory.CompanionTheory.RealMult (cp)
open GlobalTheory.CompanionTheory.RealMult.BdSqProof (d_sq sum_cp cp_jacobi)
open CompanionTheory.D.LK (Pos key)
open Formalism.REAL (GlRel)
variable {n : ℕ}
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem P2M_GlobalTheory_CompanionTheory_PairMult_COU_lift_ann__96549fd1eb9a (T : V →ₗ[ℂ] W) (i : Lt n) (x : Cq n V) :
    liftq n T (annq i x) = annq i (liftq n T x) := by sorry

alias «GlobalTheory».«CompanionTheory».«PairMult».«COU».«lift_ann'» := P2M_GlobalTheory_CompanionTheory_PairMult_COU_lift_ann__96549fd1eb9a
