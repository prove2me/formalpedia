-- Prove2me | Theorems.hex_a0.hex_e8.Thm_GlobalTheory_CompanionTheory_IwasawaBound_lower_row_pt
-- name    : GlobalTheory.CompanionTheory.IwasawaBound.lower_row_pt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:53:35.245483+00:00
-- url     : https://prove2.me/theorems/a0e8e4af-d355-500d-8c6f-e7d8b53312f1
-- title:
--   Iwasawa Bound: lower row pt
-- statement:
--   The Iwasawa Bound construction uses the lower row pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsAdelicNormVecMulLeMul.lean#L57-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsAdelicNormVecMulLeMul.lean#L57-L66

import Mathlib
import Definitions.hex_16.hex_d7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_TTRANS
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_ef.hex_41.Def_GroundTheory_AutomorphicForms_GL2Classical_GrowthReduction
import Definitions.hex_8d.hex_9e.Def_GroundTheory_AutomorphicForms_GL2_IdeleModuleDetOfMemMaxCompact
import Definitions.hex_ee.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsAdelicNormVecMulLeMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwasawaBound
open Matrix GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm

theorem GlobalTheory.CompanionTheory.IwasawaBound.lower_row_pt (x : 𝔸[ℚ]) (a z : Jd) (κ : G2) :
    (Pi.single 1 (1 : 𝔸[ℚ]) : Fin 2 → 𝔸[ℚ]) ᵥ* (pt x a z κ : Matrix (Fin 2) (Fin 2) 𝔸[ℚ]) =
      ((z : 𝔸[ℚ]) • (Pi.single 1 (1 : 𝔸[ℚ]) : Fin 2 → 𝔸[ℚ])) ᵥ* (κ : Matrix (Fin 2) (Fin 2) 𝔸[ℚ]) := by sorry
