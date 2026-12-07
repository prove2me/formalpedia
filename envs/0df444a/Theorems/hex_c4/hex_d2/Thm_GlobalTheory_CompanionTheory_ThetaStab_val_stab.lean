-- Prove2me | Theorems.hex_c4.hex_d2.Thm_GlobalTheory_CompanionTheory_ThetaStab_val_stab
-- name    : GlobalTheory.CompanionTheory.ThetaStab.val_stab
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:38:36.866416+00:00
-- url     : https://prove2.me/theorems/c4d2b432-5475-5cd5-a65c-c12162749c86
-- title:
--   Theta Stab: val stab
-- statement:
--   The Theta Stab construction uses the val stab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedLocalThetaLocallyConstant.lean#L17-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedLocalThetaLocallyConstant.lean#L17-L40

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_99.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LFunctionEquationGlobal
import Definitions.hex_f5.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FieldWeilActionLocallyConstantStatement
import Definitions.hex_dc.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitWeilActionTorusEquivariantStatement
import Definitions.hex_88.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitWeilActionLocallyConstantStatement
import Definitions.hex_6f.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedLocalThetaLocallyConstant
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaStab

theorem GlobalTheory.CompanionTheory.ThetaStab.val_stab : ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 → ∀ (c : HeckeCharacter K) (v : Pl) (L : LM c v),
  L.ok → ∀ g₀ : GL (Fin 2) (Qv v), L.plus g₀ → ∃ U ∈ nhds g₀, ∀ g ∈ U, ∀ (τ : (Qv v)ˣ) (ξ : K),
    (L.tw τ).val g ξ = (L.tw τ).val g₀ ξ := by sorry
