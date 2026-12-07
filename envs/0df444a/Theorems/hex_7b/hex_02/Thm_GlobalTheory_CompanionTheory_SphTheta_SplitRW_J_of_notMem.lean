-- Prove2me | Theorems.hex_7b.hex_02.Thm_GlobalTheory_CompanionTheory_SphTheta_SplitRW_J_of_notMem
-- name    : GlobalTheory.CompanionTheory.SphTheta.SplitRW.J_of_notMem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:32:13.267733+00:00
-- url     : https://prove2.me/theorems/7b02c181-1830-57af-a9de-7f69c933264e
-- title:
--   Split RW: J of not Mem
-- statement:
--   The Split RW construction uses the J of not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableIntIndMul.lean#L112-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableIntIndMul.lean#L112-L156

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

theorem GlobalTheory.CompanionTheory.SphTheta.SplitRW.J_of_notMem (hχ : IsStd χ) {δ : F} (hδ : δ ∉ 𝒪[F]) (y₁ y₂ : F) :
    J χ δ y₁ y₂ = (((modulus δ : ℝ)⁻¹ : ℝ) : ℂ) * (χ (-(y₁ * y₂ / δ)) : ℂ) *
      intInd (y₁ / δ) * intInd (y₂ / δ) := by sorry
