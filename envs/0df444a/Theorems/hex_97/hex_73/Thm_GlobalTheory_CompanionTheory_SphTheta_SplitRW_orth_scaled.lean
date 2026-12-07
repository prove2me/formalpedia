-- Prove2me | Theorems.hex_97.hex_73.Thm_GlobalTheory_CompanionTheory_SphTheta_SplitRW_orth_scaled
-- name    : GlobalTheory.CompanionTheory.SphTheta.SplitRW.orth_scaled
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:54:20.845833+00:00
-- url     : https://prove2.me/theorems/9773a611-4dde-56a0-95c3-1f3b3013355b
-- title:
--   Split RW: orth scaled
-- statement:
--   The Split RW construction uses the orth scaled property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableIntIndMul.lean#L73-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableIntIndMul.lean#L73-L82

import Mathlib
import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_47.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultHaarConstToRealNeZero
import Definitions.hex_80.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableIntIndMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 GlobalTheory.CompanionTheory.SphTheta
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphTheta GlobalTheory.CompanionTheory.SphTheta.SplitRW
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {χ : AddChar F Circle}

theorem GlobalTheory.CompanionTheory.SphTheta.SplitRW.orth_scaled (hχ : IsStd χ) {D : F} (hD : D ≠ 0) (t : F) :
    ∫ p, intInd (p * D) * (χ (t * p) : ℂ) ∂(haarIntegers F) =
      (((modulus D : ℝ)⁻¹ : ℝ) : ℂ) * intInd (t / D) := by sorry
