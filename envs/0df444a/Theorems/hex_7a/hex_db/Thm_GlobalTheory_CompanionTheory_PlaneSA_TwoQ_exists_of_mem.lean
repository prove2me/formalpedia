-- Prove2me | Theorems.hex_7a.hex_db.Thm_GlobalTheory_CompanionTheory_PlaneSA_TwoQ_exists_of_mem
-- name    : GlobalTheory.CompanionTheory.PlaneSA.TwoQ.exists_of_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:07:29.741744+00:00
-- url     : https://prove2.me/theorems/7adb0004-68f8-531b-9352-91da5b4ab4da
-- title:
--   Two Q: exists of mem
-- statement:
--   The Two Q construction uses the exists of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PlaneApproxOfQuaternionApprox.lean#L166-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PlaneApproxOfQuaternionApprox.lean#L166-L202

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_4c.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AnisotropicQuaternionNormOneCompactStatement
import Definitions.hex_ee.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinitePlaceNormOneCompactSupportStatement
import Definitions.hex_df.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneApproxOfQuaternionApprox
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.TwoQ
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {d β : F} {R : Type} [CommRing R] [Algebra F R]
variable (b : Module.Basis (Fin 2) F E) {ξ : E}
variable {b}

theorem GlobalTheory.CompanionTheory.PlaneSA.TwoQ.exists_of_mem (hb0 : b 0 = 1) (hb1 : b 1 = ξ) (σ : E →ₐ[F] E) (hξ : ξ ^ 2 = algebraMap F E d)
    (hσ : σ ξ = -ξ) (g : HA R σ (J2 E β))
    (hdet : ((HA.mat R σ (J2 E β) g).1 : Matrix (Fin 2) (Fin 2) (R ⊗[F] E)).det = 1) :
    ∃ (x : Q d β R) (hx : qn x = 1), g = toHA σ hξ hσ x hx := by sorry
