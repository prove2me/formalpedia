-- Prove2me | Theorems.hex_d5.hex_c6.Thm_GlobalTheory_CompanionTheory_ThetaFin_tw_one
-- name    : GlobalTheory.CompanionTheory.ThetaFin.tw_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:12:34.904911+00:00
-- url     : https://prove2.me/theorems/d5c6b482-1121-5b51-8c14-a7064cfc826c
-- title:
--   Theta Fin: tw one
-- statement:
--   The Theta Fin construction uses the tw one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProductThetaLocallyConstantBounded.lean#L21-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProductThetaLocallyConstantBounded.lean#L21-L28

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_01.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFinsetFinAtMemIntegralGL
import Definitions.hex_1b.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitMeasureFiniteCompactSupport
import Definitions.hex_ed.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EventuallyFinAtMemAndIntegralGL
import Definitions.hex_59.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedLocalThetaLocallyConstantStatement
import Definitions.hex_a8.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedLocalThetaBoundedIntegralStatement
import Definitions.hex_32.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousTwistedLocalThetaInTorusStatement
import Definitions.hex_c3.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedThetaValueIndicatorStatement
import Definitions.hex_88.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductThetaLocallyConstantBounded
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaFin
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.CompanionTheory.ThetaFin.tw_one {c : HeckeCharacter K} {v : Pl} (L : LM c v) : L.tw 1 = L := by sorry
