-- Prove2me | Theorems.hex_d7.hex_09.Thm_GlobalTheory_LatPair_StabScal_eq_scalar_smul_of_stab
-- name    : GlobalTheory.LatPair.StabScal.eq_scalar_smul_of_stab
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-14T05:37:58.890162+00:00
-- url     : https://prove2.me/theorems/d7096b47-2b48-55c5-8d79-c75105464dc0
-- title:
--   Stab Scal: eq scalar smul of stab
-- statement:
--   The Stab Scal construction uses the eq scalar smul of stab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LatticeResiduePairEqScalarOfSameStabilizer.lean#L119-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LatticeResiduePairEqScalarOfSameStabilizer.lean#L119-L198

import Mathlib
import Definitions.hex_6f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormOneAtOne
import Definitions.hex_30.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalLatticeExistsScalarBoundAttainedStatement
import Definitions.hex_d8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TransvectionStableLocalLatticeShapeStatement
import Definitions.hex_4f.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TransvectionInvariantPairFunctionalResidueStatement
import Definitions.hex_6d.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NoTransvectionInvariantPairOnScaledKernelStatement
import Definitions.hex_65.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticeResiduePairEqScalarOfSameStabilizer
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.Core.Rk GlobalTheory.Core.Mi
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (latV Moves MonoAt OrthAt PrimAt idAt intAt grpAt colMul Lat SplitPt GoodBF GluedCore IsSumFrame)
open GlobalTheory.SeeSaw (idV dI FI)
open ValuativeRel
open GlobalTheory.Core.Mi.LatMatch
open IsLocalRing
noncomputable section
open GlobalTheory GlobalTheory.LatPair GlobalTheory.LatPair.StabScal

theorem GlobalTheory.LatPair.StabScal.eq_scalar_smul_of_stab : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : Type) [Fintype n] [DecidableEq n] (P P' : GlobalTheory.LatPair.Pair k n), 3 ≤ Fintype.card n → (∀ g : GL n k, g • P = P ↔ g • P' = P') → ∃ (g : GL n k) (s : k), s ≠ 0 ∧ g.val = s • (1 : Matrix n n k) ∧ P' = g • P := by sorry
