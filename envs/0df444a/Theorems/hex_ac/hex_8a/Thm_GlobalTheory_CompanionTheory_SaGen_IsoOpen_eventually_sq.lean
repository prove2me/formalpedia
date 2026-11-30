-- Prove2me | Theorems.hex_ac.hex_8a.Thm_GlobalTheory_CompanionTheory_SaGen_IsoOpen_eventually_sq
-- name    : GlobalTheory.CompanionTheory.SaGen.IsoOpen.eventually_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:13:02.748428+00:00
-- url     : https://prove2.me/theorems/ac8ac580-f780-5bdc-b2ca-6a1a7afcdf83
-- title:
--   Iso Open: eventually sq
-- statement:
--   The Iso Open construction uses the eventually sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsotropicPlaneOpenNear.lean#L203-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsotropicPlaneOpenNear.lean#L203-L226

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

theorem GlobalTheory.CompanionTheory.SaGen.IsoOpen.eventually_sq {X K : Type} [TopologicalSpace X] [NontriviallyNormedField K] [CompleteSpace K]
    (h2 : (2 : K) ≠ 0) (s g n : X → K) (x₀ : X) (cs : Continuous s) (cg : Continuous g) (cn : Continuous n)
    (s0 : s x₀ = 2) (g0 : g x₀ = -2) (n0 : n x₀ = 0) :
    ∀ᶠ p in 𝓝 x₀, s p ≠ 0 ∧ s p * g p - n p ≠ 0 ∧ ∃ t : K, t * t * (s p * g p - n p) = -(s p * s p) := by sorry
