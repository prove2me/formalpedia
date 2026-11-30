-- Prove2me | Theorems.hex_cb.hex_cd.Thm_GlobalTheory_CompanionTheory_PlaneSA_Additive_exists_supported
-- name    : GlobalTheory.CompanionTheory.PlaneSA.Additive.exists_supported
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:05:42.411224+00:00
-- url     : https://prove2.me/theorems/cbcd1c1e-1855-52b8-a73f-5e1d181e180e
-- title:
--   Additive: exists supported
-- statement:
--   The Additive construction uses the exists supported property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeakApproximationIntegral.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeakApproximationIntegral.lean#L32-L34

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
import Definitions.hex_76.hex_fb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsSupported
import Definitions.hex_e2.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeakApproximationIntegral
import Theorems.hex_5d.hex_7e.Thm_UpperTheory_Reformulated_B_Qo8_exists_supported

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology NumberField.mixedEmbedding
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.Additive
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.CompanionTheory.PlaneSA.Additive.exists_supported (p : HeightOneSpectrum (𝓞 F)) :
    ∃ π : 𝓞 F, π ≠ 0 ∧ π ∈ p.asIdeal ∧ ∀ v : HeightOneSpectrum (𝓞 F), v ≠ p → π ∉ v.asIdeal := by sorry
