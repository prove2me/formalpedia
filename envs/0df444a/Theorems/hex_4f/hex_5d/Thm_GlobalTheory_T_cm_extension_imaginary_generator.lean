-- Prove2me | Theorems.hex_4f.hex_5d.Thm_GlobalTheory_T_cm_extension_imaginary_generator
-- name    : GlobalTheory.T.cm_extension_imaginary_generator
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:03:26.3452+00:00
-- url     : https://prove2.me/theorems/4f5d411f-0de2-57ee-80ae-e6aeda2202b1
-- title:
--   T: cm extension imaginary generator
-- statement:
--   The T construction uses the cm extension imaginary generator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CmExtensionImaginaryGeneratorStatement.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CmExtensionImaginaryGeneratorStatement.lean#L9-L11

import Mathlib
import Definitions.hex_af.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CmExtensionImaginaryGenerator
import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_4f.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CmExtensionImaginaryGeneratorStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cm_extension_imaginary_generator : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E),
  IsCMExt F E σ → ∃ d : F, (∀ r : F, r ^ 2 ≠ d) ∧ ∃ ξ : E, ξ ^ 2 = algebraMap F E d ∧ σ ξ = -ξ := by sorry
