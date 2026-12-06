-- Prove2me | Theorems.hex_be.hex_d1.Thm_GlobalTheory_JacLineSplit_Eigen_chainLagrange_basis_eq
-- name    : GlobalTheory.JacLineSplit.Eigen.chainLagrange_basis_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:11:43.766933+00:00
-- url     : https://prove2.me/theorems/bed127f4-e19c-5e12-b329-ff847c6adde4
-- title:
--   Eigen: chain Lagrange basis eq
-- statement:
--   The Eigen construction uses the chain Lagrange basis eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/LineCellScalars.lean#L70-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/LineCellScalars.lean#L70-L85

import Mathlib
import Definitions.hex_b1.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinePlace
import Definitions.hex_16.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorOfCharCentral
import Definitions.hex_37.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SizeMatrixCharacterLeviBlockExists
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_5a.hex_91.Def_Development_AutomorphicArithmetic_LocalEmbeddings_LineCellScalars
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.CuspBlock GlobalTheory.JacLineSplit
noncomputable section
open GlobalTheory GlobalTheory.JacLineSplit GlobalTheory.JacLineSplit.Eigen
open Polynomial

theorem GlobalTheory.JacLineSplit.Eigen.chainLagrange_basis_eq {M : ℕ} (lam : Fin M → ℂ) (t : Fin M) :
    Lagrange.basis Finset.univ lam t =
      C (∏ j ∈ Finset.univ.erase t, (lam t - lam j)⁻¹) *
        ∏ s ∈ Finset.range M, (if s = t.val then 1 else
          (X - C (if h : s < M then lam ⟨s, h⟩ else 0))) := by sorry
