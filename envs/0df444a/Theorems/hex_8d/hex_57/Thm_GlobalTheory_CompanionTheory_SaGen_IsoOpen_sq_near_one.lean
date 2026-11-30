-- Prove2me | Theorems.hex_8d.hex_57.Thm_GlobalTheory_CompanionTheory_SaGen_IsoOpen_sq_near_one
-- name    : GlobalTheory.CompanionTheory.SaGen.IsoOpen.sq_near_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:13:12.577677+00:00
-- url     : https://prove2.me/theorems/8d57e51a-4408-50a1-80ee-2df370074123
-- title:
--   Iso Open: sq near one
-- statement:
--   The Iso Open construction uses the sq near one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsotropicPlaneOpenNear.lean#L88-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsotropicPlaneOpenNear.lean#L88-L95

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_b5.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsotropicPlaneOpenNear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.IsoOpen

theorem GlobalTheory.CompanionTheory.SaGen.IsoOpen.sq_near_one {K : Type} [NontriviallyNormedField K] [CompleteSpace K] (h2 : (2 : K) ≠ 0) :
    ∀ᶠ y in 𝓝 (1 : K), ∃ t : K, t * t = y := by sorry
