-- Prove2me | Theorems.hex_d9.hex_51.Thm_GlobalTheory_CompanionTheory_QuotVan_lev_mul
-- name    : GlobalTheory.CompanionTheory.QuotVan.lev_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:42:55.884622+00:00
-- url     : https://prove2.me/theorems/d9515a5a-8882-5baa-b5cc-546cf691591d
-- title:
--   Quot Van: lev mul
-- statement:
--   The Quot Van construction uses the lev mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsMulRightInvariantOfCenter.lean#L126-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsMulRightInvariantOfCenter.lean#L126-L165

import Mathlib
import Definitions.hex_0f.hex_5a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotVanish
import Definitions.hex_a1.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralEqSmulIntegralAvg
import Definitions.hex_f2.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsIsometryFlagOfEquiv
import Definitions.hex_fc.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwCentPreservesFlag
import Definitions.hex_f5.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfCommuteOfSeparable
import Definitions.hex_a2.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableNilrad
import Definitions.hex_7b.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_KillingFormDiffCartanInvolution
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_e9.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMulRightInvariantOfCenter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QuotVan
variable {R : Type*} [Ring R]

theorem GlobalTheory.CompanionTheory.QuotVan.lev_mul {p₁ p₂ p₃ a b : R} (hs : p₁ + p₂ + p₃ = 1)
    (o12 : p₁ * p₂ = 0) (o13 : p₁ * p₃ = 0) (o21 : p₂ * p₁ = 0) (o23 : p₂ * p₃ = 0)
    (o31 : p₃ * p₁ = 0) (o32 : p₃ * p₂ = 0) (ab : a * b = 1)
    (a21 : p₂ * a * p₁ = 0) (a31 : p₃ * a * p₁ = 0) (a32 : p₃ * a * p₂ = 0)
    (b21 : p₂ * b * p₁ = 0) (b32 : p₃ * b * p₂ = 0) (b31 : p₃ * b * p₁ = 0) :
    lev p₁ p₂ p₃ a * lev p₁ p₂ p₃ b = 1 := by sorry
