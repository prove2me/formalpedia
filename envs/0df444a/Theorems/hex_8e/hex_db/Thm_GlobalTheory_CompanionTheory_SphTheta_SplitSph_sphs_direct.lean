-- Prove2me | Theorems.hex_8e.hex_db.Thm_GlobalTheory_CompanionTheory_SphTheta_SplitSph_sphs_direct
-- name    : GlobalTheory.CompanionTheory.SphTheta.SplitSph.sphs_direct
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:48:11.561487+00:00
-- url     : https://prove2.me/theorems/8edb6802-335e-5834-99a6-4de1437f8c14
-- title:
--   Split Sph: sphs direct
-- statement:
--   The Split Sph construction uses the sphs direct property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitSphericalVectorTheta.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitSphericalVectorTheta.lean#L13-L16

import Mathlib
import Definitions.hex_7b.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_REALTH
import Definitions.hex_ee.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitStandardVector
import Definitions.hex_91.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitSphericalVectorTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th ComplexConjugate
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphTheta GlobalTheory.CompanionTheory.SphTheta.SplitSph

theorem GlobalTheory.CompanionTheory.SphTheta.SplitSph.sphs_direct : Ad3.K.QuadraticBaseChangeGL3.Th.SPHS := by sorry
