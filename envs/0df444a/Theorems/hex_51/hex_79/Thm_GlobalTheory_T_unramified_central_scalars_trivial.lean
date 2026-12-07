-- Prove2me | Theorems.hex_51.hex_79.Thm_GlobalTheory_T_unramified_central_scalars_trivial
-- name    : GlobalTheory.T.unramified_central_scalars_trivial
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:01:39.286491+00:00
-- url     : https://prove2.me/theorems/5179d82c-bf31-5322-9de1-75bf221680e4
-- title:
--   T: unramified central scalars trivial
-- statement:
--   The T construction uses the unramified central scalars trivial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedCentralScalarsTrivialStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedCentralScalarsTrivialStatement.lean#L14-L15

import Mathlib
import Definitions.hex_b7.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedCentralScalarsTrivial
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_6b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmR
import Definitions.hex_2c.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedCentralScalarsTrivialStatement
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

theorem GlobalTheory.T.unramified_central_scalars_trivial : ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 → ∀ (c : HeckeCharacter K) (v : Pl) (m : LM c v), Unr c v → m.ok → ∀ a ∈ unQ v, omW m a = 1 ∧ om0 m a = 1 := by sorry
