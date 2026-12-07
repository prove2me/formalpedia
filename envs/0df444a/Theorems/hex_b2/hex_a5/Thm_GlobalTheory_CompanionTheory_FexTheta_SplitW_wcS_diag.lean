-- Prove2me | Theorems.hex_b2.hex_a5.Thm_GlobalTheory_CompanionTheory_FexTheta_SplitW_wcS_diag
-- name    : GlobalTheory.CompanionTheory.FexTheta.SplitW.wcS_diag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:33:36.01755+00:00
-- url     : https://prove2.me/theorems/b2a58709-4dd0-5081-8b20-bfde438d9775
-- title:
--   Split W: wc S diag
-- statement:
--   The Split W construction uses the wc S diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitWhittakerDiagonalNorm.lean#L32-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitWhittakerDiagonalNorm.lean#L32-L57

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_2d.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitPlaceEmbeddingPropertiesStatement
import Definitions.hex_6c.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalComponentRationalIdeleStatement
import Definitions.hex_29.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitWeilActionDiagonalStatement
import Definitions.hex_dc.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitWeilActionTorusEquivariantStatement
import Definitions.hex_99.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LFunctionEquationGlobal
import Definitions.hex_4e.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitWhittakerDiagonalNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FexTheta GlobalTheory.CompanionTheory.FexTheta.SplitW
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.FexTheta.SplitW.wcS_diag [CharZero F] (χ : AddChar F Circle) (hχ : Continuous χ) (hχ1 : χ ≠ 1) (c₁ c₂ : Fˣ →* ℂˣ)
    (Φ : F × F → ℂ) (hl : IsLocallyConstant Φ) (hc : HasCompactSupport Φ) (g : GL (Fin 2) F) (ξ₁ ξ₂ : Fˣ) :
    GL2LocalData.WcS χ c₁ c₂ Φ (dg2 (ξ₁ * ξ₂) 1 * g) =
      ((c₁ ξ₁ : ℂˣ) : ℂ) * ((c₂ ξ₂ : ℂˣ) : ℂ) * mp (ξ₁ * ξ₂) (1 / 2) *
        ∫ x : Fˣ, ((c₁ x * (c₂ x)⁻¹ : ℂˣ) : ℂ) *
          GL2LocalData.piS χ c₁ g (fun y => Φ (y * ((x : F), ((x⁻¹ : Fˣ) : F)))) ((ξ₁ : F), (ξ₂ : F)) ∂multHaar F := by sorry
