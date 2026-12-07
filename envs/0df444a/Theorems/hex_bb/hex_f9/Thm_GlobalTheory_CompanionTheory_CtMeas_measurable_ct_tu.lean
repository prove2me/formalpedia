-- Prove2me | Theorems.hex_bb.hex_f9.Thm_GlobalTheory_CompanionTheory_CtMeas_measurable_ct_tu
-- name    : GlobalTheory.CompanionTheory.CtMeas.measurable_ct_tu
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:47:53.848396+00:00
-- url     : https://prove2.me/theorems/bbf9b195-1f02-5194-bf3a-2e421d3b81ba
-- title:
--   Ct Meas: measurable ct tu
-- statement:
--   The Ct Meas construction uses the measurable ct tu property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedCoefficientMeasurableBounded.lean#L42-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedCoefficientMeasurableBounded.lean#L42-L56

import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_bc.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedCoefficientMeasurableBounded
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CtMeas

theorem GlobalTheory.CompanionTheory.CtMeas.measurable_ct_tu {K : Type} [Field K] [NumberField K] {c : HeckeCharacter K} {v : Pl} (D : LM c v)
    (Sv : Finset Pl) (m : Pl →₀ ℤ) : Measurable (fun u => D.ct (tu Sv m u v)) := by sorry
