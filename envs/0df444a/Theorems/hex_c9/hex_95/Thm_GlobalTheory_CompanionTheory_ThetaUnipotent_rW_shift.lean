-- Prove2me | Theorems.hex_c9.hex_95.Thm_GlobalTheory_CompanionTheory_ThetaUnipotent_rW_shift
-- name    : GlobalTheory.CompanionTheory.ThetaUnipotent.rW_shift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:52:36.863971+00:00
-- url     : https://prove2.me/theorems/c995b8ff-89d2-590c-9511-2f4974b0a1ec
-- title:
--   Theta Unipotent: r W shift
-- statement:
--   The Theta Unipotent construction uses the r W shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaUnipotentInvariance.lean#L26-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaUnipotentInvariance.lean#L26-L56

import Mathlib
import Definitions.hex_7b.hex_f0.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_GENSL
import Definitions.hex_e4.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalWhittakerUnipotentCharacter
import Definitions.hex_99.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LFunctionEquationGlobal
import Definitions.hex_01.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFinsetFinAtMemIntegralGL
import Definitions.hex_70.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedThetaValueIndicator
import Definitions.hex_0f.hex_09.Def_GroundTheory_GlobalFields_SemilocalAlgebras_NormTrace
import Definitions.hex_6e.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaUnipotentInvariance
import Theorems.hex_18.hex_5e.Thm_GlobalTheory_CompanionTheory_WeilPsi_rW_shift
import Theorems.hex_18.hex_78.Thm_GlobalTheory_CompanionTheory_WeilSplit_Uni_rW_shift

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
open GroundTheory.Global.AdicLiesOver
open Ad3.R (G2 Jd md KA LInv pri dia2 pt)
open scoped NumberField.AdeleRing ValuativeRel ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaUnipotent
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]

theorem GlobalTheory.CompanionTheory.ThetaUnipotent.rW_shift (χ : AddChar F Circle) (σ : E ≃ₐ[F] E) (μE : Measure E) (lam : ℂ) (a b c d x : F)
    (hc0 : c = 0 → a * d = 1) (Φ : E → ℂ) (z : E) :
    GL2LocalData.rW χ σ μE lam (a + x * c) (b + x * d) c d Φ z =
      (χ (x * Algebra.norm F z) : ℂ) * GL2LocalData.rW χ σ μE lam a b c d Φ z := by sorry
