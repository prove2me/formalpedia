-- Prove2me | Theorems.hex_b5.hex_ae.Thm_GlobalTheory_CompanionTheory_SaGen_IsoOpen_fixed_eq
-- name    : GlobalTheory.CompanionTheory.SaGen.IsoOpen.fixed_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:13:09.00138+00:00
-- url     : https://prove2.me/theorems/b5aea77b-5e05-5d76-a5fe-dd48abb2bf42
-- title:
--   Iso Open: fixed eq
-- statement:
--   The Iso Open construction uses the fixed eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsotropicPlaneOpenNear.lean#L125-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsotropicPlaneOpenNear.lean#L125-L150

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_b5.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsotropicPlaneOpenNear
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
variable {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E)

theorem GlobalTheory.CompanionTheory.SaGen.IsoOpen.fixed_eq (htr : ∀ e : E, ∃ f : F, e + σ e = algebraMap F E f) (K : Type) [Field K] [Algebra F K]
    (h2 : (2 : K) ≠ 0) {x : K ⊗[F] E} (hx : sigR K σ x = x) : ∃ t : K, x = algebraMap K (K ⊗[F] E) t := by sorry
