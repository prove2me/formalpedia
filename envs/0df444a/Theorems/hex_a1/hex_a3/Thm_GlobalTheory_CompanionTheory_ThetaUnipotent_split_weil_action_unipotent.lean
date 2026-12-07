-- Prove2me | Theorems.hex_a1.hex_a3.Thm_GlobalTheory_CompanionTheory_ThetaUnipotent_split_weil_action_unipotent
-- name    : GlobalTheory.CompanionTheory.ThetaUnipotent.split_weil_action_unipotent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:52:40.691201+00:00
-- url     : https://prove2.me/theorems/a1a39dd7-2c5e-58e8-8893-c2a416ac8236
-- title:
--   Theta Unipotent: split weil action unipotent
-- statement:
--   The Theta Unipotent construction uses the split weil action unipotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaUnipotentInvariance.lean#L104-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaUnipotentInvariance.lean#L104-L118

import Mathlib
import Definitions.hex_7b.hex_f0.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_GENSL
import Definitions.hex_e4.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalWhittakerUnipotentCharacter
import Definitions.hex_99.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LFunctionEquationGlobal
import Definitions.hex_01.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFinsetFinAtMemIntegralGL
import Definitions.hex_70.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedThetaValueIndicator
import Definitions.hex_0f.hex_09.Def_GroundTheory_GlobalFields_SemilocalAlgebras_NormTrace
import Definitions.hex_6e.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaUnipotentInvariance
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

theorem GlobalTheory.CompanionTheory.ThetaUnipotent.split_weil_action_unipotent (χ : AddChar F Circle) (c₁ : Fˣ →* ℂˣ) (x : F) (g : GL (Fin 2) F) (Φ : F × F → ℂ)
    (z : F × F) :
    GL2LocalData.piS χ c₁ (uni2 x * g) Φ z =
      (χ (x * Algebra.norm F z) : ℂ) * GL2LocalData.piS χ c₁ g Φ z := by sorry
