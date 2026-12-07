-- Prove2me | Theorems.hex_87.hex_06.Thm_GlobalTheory_CompanionTheory_SphTheta_SplitRW_rW_ne
-- name    : GlobalTheory.CompanionTheory.SphTheta.SplitRW.rW_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:54:14.914217+00:00
-- url     : https://prove2.me/theorems/8706f1a2-9a2c-5274-8f36-84c8180b7781
-- title:
--   Split RW: r W ne
-- statement:
--   The Split RW construction uses the r W ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableIntIndMul.lean#L195-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableIntIndMul.lean#L195-L254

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

theorem GlobalTheory.CompanionTheory.SphTheta.SplitRW.rW_ne (hχ : IsStd χ) {a b c d D : F} (hD : D ≠ 0) (hc : c ≠ 0) (u : Fˣ) :
    Ad3.K.GL2LocalData.rW χ Ad3.K.GL2LocalData.swapE ((selfDualMeasure χ).prod (selfDualMeasure χ)) 1 (a / D) b
        (c / D) d (fun x => phiS (x * (D, 1))) ((u : F), ((u⁻¹ : Fˣ) : F)) =
      (((modulus c : ℝ)⁻¹ : ℝ) : ℂ) * (χ (a / c) : ℂ) *
        J χ (d / c) (((u⁻¹ : Fˣ) : F) / c) (D * u / c) := by sorry
