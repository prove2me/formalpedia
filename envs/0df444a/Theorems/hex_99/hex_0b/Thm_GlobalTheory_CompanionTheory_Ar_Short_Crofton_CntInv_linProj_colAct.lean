-- Prove2me | Theorems.hex_99.hex_0b.Thm_GlobalTheory_CompanionTheory_Ar_Short_Crofton_CntInv_linProj_colAct
-- name    : GlobalTheory.CompanionTheory.Ar.Short.Crofton.CntInv.linProj_colAct
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:15:30.097564+00:00
-- url     : https://prove2.me/theorems/990b5bd7-cfc5-5418-b910-2edb36390b0b
-- title:
--   Cnt Inv: lin Proj col Act
-- statement:
--   The Cnt Inv construction uses the lin Proj col Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/FibreCountRotationInvariant.lean#L99-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/FibreCountRotationInvariant.lean#L99-L106

import Mathlib
import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_aa.hex_28.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FibreCountRotationInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Short GlobalTheory.CompanionTheory.Ar.Short.Crofton GlobalTheory.CompanionTheory.Ar.Short.Crofton.CntInv
noncomputable section

theorem GlobalTheory.CompanionTheory.Ar.Short.Crofton.CntInv.linProj_colAct {m n : ℕ}
    (V : EuclideanSpace ℂ (Fin m) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin m)) (π : Fin m → Fin n → ℂ)
    (y : EuclideanSpace ℂ (Fin n)) : linProj (colAct V π) y = V (linProj π y) := by sorry
