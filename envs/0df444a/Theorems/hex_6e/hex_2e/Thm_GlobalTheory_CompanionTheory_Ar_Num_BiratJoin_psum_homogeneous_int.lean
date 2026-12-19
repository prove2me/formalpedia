-- Prove2me | Theorems.hex_6e.hex_2e.Thm_GlobalTheory_CompanionTheory_Ar_Num_BiratJoin_psum_homogeneous_int
-- name    : GlobalTheory.CompanionTheory.Ar.Num.BiratJoin.psum_homogeneous_int
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T04:12:37.931851+00:00
-- url     : https://prove2.me/theorems/6e2eb260-989d-5a68-9a57-010167e44524
-- title:
--   Birat Join: psum homogeneous int
-- statement:
--   The Birat Join construction uses the psum homogeneous int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ModelOverPrimePermModuleLattice.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ModelOverPrimePermModuleLattice.lean#L11-L16

import Mathlib
import Definitions.hex_3d.hex_83.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericBaseExtensionStatement
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_fb.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ModelOverPrimePermModuleLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg restrictChart fnField ck rootNum SameGeneric LatLE IsPull IsPullBC)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.BiratJoin

theorem GlobalTheory.CompanionTheory.Ar.Num.BiratJoin.psum_homogeneous_int (σ : Type) [Fintype σ] (n : ℕ) :
    (psum σ ℤ n).IsHomogeneous n := by sorry
