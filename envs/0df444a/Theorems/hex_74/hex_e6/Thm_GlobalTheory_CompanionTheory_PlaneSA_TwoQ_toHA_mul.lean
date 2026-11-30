-- Prove2me | Theorems.hex_74.hex_e6.Thm_GlobalTheory_CompanionTheory_PlaneSA_TwoQ_toHA_mul
-- name    : GlobalTheory.CompanionTheory.PlaneSA.TwoQ.toHA_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:08:17.715387+00:00
-- url     : https://prove2.me/theorems/74e67aa3-766b-5689-aa3d-93e96e8f1645
-- title:
--   Two Q: to HA mul
-- statement:
--   The Two Q construction uses the to HA mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PlaneApproxOfQuaternionApprox.lean#L243-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PlaneApproxOfQuaternionApprox.lean#L243-L249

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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {d β : F}

theorem GlobalTheory.CompanionTheory.PlaneSA.TwoQ.toHA_mul {R : Type} [CommRing R] [Algebra F R] (σ : E →ₐ[F] E) {ξ : E} (hξ : ξ ^ 2 = algebraMap F E d)
    (hσ : σ ξ = -ξ) {x y z : Q d β R} (hx : qn x = 1) (hy : qn y = 1) (hz : qn z = 1) (e : z = x * y) :
    toHA σ hξ hσ z hz = toHA σ hξ hσ x hx * toHA σ hξ hσ y hy := by sorry
