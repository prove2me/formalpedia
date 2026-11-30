-- Prove2me | Theorems.hex_a8.hex_3c.Thm_GlobalTheory_CompanionTheory_PlaneSA_TwoQ_cont_th
-- name    : GlobalTheory.CompanionTheory.PlaneSA.TwoQ.cont_th
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:25:49.767295+00:00
-- url     : https://prove2.me/theorems/a83c55f5-e860-54d4-a25b-811b53e422f9
-- title:
--   Two Q: cont th
-- statement:
--   The Two Q construction uses the cont th property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PlaneApproxOfQuaternionApprox.lean#L212-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PlaneApproxOfQuaternionApprox.lean#L212-L226

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_4c.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AnisotropicQuaternionNormOneCompactStatement
import Definitions.hex_ee.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinitePlaceNormOneCompactSupportStatement
import Definitions.hex_df.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneApproxOfQuaternionApprox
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

theorem GlobalTheory.CompanionTheory.PlaneSA.TwoQ.cont_th (ξ : E) : Continuous fun x : Q d β (AF F) => thR (AF F) E ξ x := by sorry
