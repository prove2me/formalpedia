-- Prove2me | Theorems.hex_5d.hex_96.Thm_GlobalTheory_CompanionTheory_PlaneSA_Split_one_mem_SAQ
-- name    : GlobalTheory.CompanionTheory.PlaneSA.Split.one_mem_SAQ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:07:04.286581+00:00
-- url     : https://prove2.me/theorems/5d963b62-0848-5d45-b4b2-360e944a6ef5
-- title:
--   Split: one mem SAQ
-- statement:
--   The Split construction uses the one mem SAQ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionIsotropicSplitAllPlaces.lean#L339-L340
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionIsotropicSplitAllPlaces.lean#L339-L340

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_e2.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeakApproximationIntegral
import Definitions.hex_09.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StrongApproxClosureMul
import Definitions.hex_77.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupportProductOverPlaces
import Definitions.hex_6e.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicQuaternionNeighbourhood
import Definitions.hex_e5.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionIsotropicSplitAllPlaces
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.Split
variable {F : Type} [Field F] [NumberField F] {d β : F}

theorem GlobalTheory.CompanionTheory.PlaneSA.Split.one_mem_SAQ (s : Pl F) : (1 : Q d β (AF F)) ∈ SAQ d β s := by sorry
