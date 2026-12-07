-- Prove2me | Theorems.hex_96.hex_3d.Thm_GlobalTheory_T_adelic_realPart_properties
-- name    : GlobalTheory.T.adelic_realPart_properties
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:04:01.213142+00:00
-- url     : https://prove2.me/theorems/963d3d4c-65fd-59e9-8431-fdb4bac9c6b8
-- title:
--   T: adelic real Part properties
-- statement:
--   The T construction uses the adelic real Part properties property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdelicRealPartPropertiesStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdelicRealPartPropertiesStatement.lean#L14-L15

import Mathlib
import Definitions.hex_02.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicRealPartProperties
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_6b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmR
import Definitions.hex_d1.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicRealPartPropertiesStatement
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
open GlobalTheory.CompanionTheory.CenTheta
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.adelic_realPart_properties : (∀ (v : Pl) (a b : Jd), finAt v (dg2 a b : G2) = dg2 (Ad3.R.lc v a) (Ad3.R.lc v b)) ∧ (∀ g h : G2, GL2Classical.realPart (g * h) = GL2Classical.realPart g * GL2Classical.realPart h) ∧ (∀ a b : Jd, GL2Classical.realPart (dg2 a b : G2) = dg2 (RationalIdeles.realPart a) (RationalIdeles.realPart b)) ∧ (∀ z : Jd, ∃ S : Finset Pl, ∀ v ∉ S, Ad3.R.lc v z ∈ unQ v) := by sorry
