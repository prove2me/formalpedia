-- Prove2me | Theorems.hex_c0.hex_d3.Thm_GlobalTheory_CompanionTheory_PlaneSA_ConjQ_mul_star_of_orth
-- name    : GlobalTheory.CompanionTheory.PlaneSA.ConjQ.mul_star_of_orth
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:05:16.943572+00:00
-- url     : https://prove2.me/theorems/c0d38a21-4a67-5bf2-824a-4d50189f2230
-- title:
--   Conj Q: mul star of orth
-- statement:
--   The Conj Q construction uses the mul star of orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionNormOneConjugate.lean#L53-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionNormOneConjugate.lean#L53-L63

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_72.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionNormOneConjugate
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.ConjQ
variable {F K : Type} [Field F] [Field K] [Algebra F K] {d β : F}

theorem GlobalTheory.CompanionTheory.PlaneSA.ConjQ.mul_star_of_orth (z b : Q d β K) (hz : z.re = 0)
    (ho : algebraMap F K d * z.imI * b.imI + algebraMap F K β * z.imJ * b.imJ -
      algebraMap F K d * algebraMap F K β * z.imK * b.imK = 0) :
    z * star b = b * z := by sorry
