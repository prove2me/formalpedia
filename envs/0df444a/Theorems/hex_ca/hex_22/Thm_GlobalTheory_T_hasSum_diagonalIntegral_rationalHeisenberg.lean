-- Prove2me | Theorems.hex_ca.hex_22.Thm_GlobalTheory_T_hasSum_diagonalIntegral_rationalHeisenberg
-- name    : GlobalTheory.T.hasSum_diagonalIntegral_rationalHeisenberg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T19:13:15.891471+00:00
-- url     : https://prove2.me/theorems/ca22a71e-67d8-53f3-ba04-05456b63336b
-- title:
--   T: has Sum diagonal Integral rational Heisenberg
-- statement:
--   The T construction uses the has Sum diagonal Integral rational Heisenberg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasSumDiagonalIntegralRationalHeisenbergStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasSumDiagonalIntegralRationalHeisenbergStatement.lean#L9-L10

import Mathlib
import Definitions.hex_d0.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSumDiagonalIntegralRationalHeisenberg
import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantForm
import Definitions.hex_d4.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSumDiagonalIntegralRationalHeisenbergStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hasSum_diagonalIntegral_rationalHeisenberg : ∀ (F : Type) [Field F] [NumberField F] (ψ : AddChar (AF F) ℂ), IsStd ψ → ∀ (κ : Type) [Fintype κ], ∃ c : ℂ, c ≠ 0 ∧ ∀ φ ∈ schA F (κ ⊕ κ), HasSum (fun uv : (κ → F) × (κ → F) => GlobalTheory.DiagForm.lDiag F κ (schr ψ (Sum.elim (fun i => algebraMap F (AF F) (uv.1 i)) 0, Sum.elim (fun i => algebraMap F (AF F) (uv.2 i)) 0) φ)) (c * thetaSum F φ) := by sorry
