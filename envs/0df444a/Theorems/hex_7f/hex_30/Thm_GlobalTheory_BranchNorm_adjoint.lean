-- Prove2me | Theorems.hex_7f.hex_30.Thm_GlobalTheory_BranchNorm_adjoint
-- name    : GlobalTheory.BranchNorm.adjoint
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:06:46.333349+00:00
-- url     : https://prove2.me/theorems/7f30aa25-72fa-511a-a94f-a3cfb933baa5
-- title:
--   Branch Norm: adjoint
-- statement:
--   The Branch Norm construction uses the adjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LastMapNorm.lean#L319-L331
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LastMapNorm.lean#L319-L331

import Mathlib
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_fd.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeightedNormSquareRows
import Definitions.hex_cb.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OrthogonalNormSquareSum
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_e8.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthNormLogBoundIffOrthBound
import Definitions.hex_8b.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BranchingAdmissibleFacts
import Definitions.hex_96.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylLastZeroInclusion
import Definitions.hex_b8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPairingLastRowMonomialReadsCoefficient
import Definitions.hex_1f.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BranchingListCharacterProduct
import Definitions.hex_b5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StatementWithTransposeOfBranching
import Definitions.hex_23.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ColAddGenRenameCastSucc
import Definitions.hex_48.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousCoeffBlockAct
import Definitions.hex_b2.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastMapNorm
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
open scoped ComplexOrder Matrix
noncomputable section
open GlobalTheory GlobalTheory.BranchNorm
open GlobalTheory.BrCompare GlobalTheory.BranchFormula GlobalTheory.IndefiniteRowSideFullHecke.ScaledCoisometryNorms
variable {K : Type} [Field K] [StarRing K] {ι : Type} [Fintype ι]
variable [CharZero K] {n : ℕ} {lam : ι → DomWeight (n + 1)} {sg : ι → DomWeight n}

theorem GlobalTheory.BranchNorm.adjoint (hI : ∀ τ, Interlace rfl (lam τ) (sg τ)) (hS : ∀ τ, SameShift (lam τ) (sg τ))
    (G' : ι → GL (Fin n) K) (G : ι → GL (Fin (n + 1)) K) (g t : ι → K) (hg : ∀ τ, g τ ≠ 0)
    (h : ∀ τ, IsBlock rfl (G τ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (G' τ : Matrix (Fin n) (Fin n) K) (g τ))
    (y : VV K sg) (x : VV K lam) :
    pairK lam (fun τ => (G τ : Matrix (Fin (n + 1)) (Fin (n + 1)) K))
        ((star (∏ τ, (t τ * g τ) ^ (-nBr (lam τ) (sg τ))) • tr K lam sg) y) x =
      pairK sg (fun τ => (G' τ : Matrix (Fin n) (Fin n) K)) y (brAt rfl lam sg t x) := by sorry
