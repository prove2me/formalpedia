-- Prove2me | Theorems.hex_d0.hex_16.Thm_GlobalTheory_CompanionTheory_PlaneSA_TwoQ_decomp
-- name    : GlobalTheory.CompanionTheory.PlaneSA.TwoQ.decomp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:07:22.484216+00:00
-- url     : https://prove2.me/theorems/d0166e69-4dae-584b-bb22-e84feaba28eb
-- title:
--   Two Q: decomp
-- statement:
--   The Two Q construction uses the decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PlaneApproxOfQuaternionApprox.lean#L141-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PlaneApproxOfQuaternionApprox.lean#L141-L147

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

theorem GlobalTheory.CompanionTheory.PlaneSA.TwoQ.decomp (hb0 : b 0 = 1) (hb1 : b 1 = ξ) (t : R ⊗[F] E) :
    t = algebraMap R (R ⊗[F] E) (co b R 0 t) + algebraMap R (R ⊗[F] E) (co b R 1 t) * inclR (F := F) R ξ := by sorry
