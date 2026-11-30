-- Prove2me | Theorems.hex_c9.hex_9d.Thm_GlobalTheory_CompanionTheory_PlaneSA_SAQ_mul_mem
-- name    : GlobalTheory.CompanionTheory.PlaneSA.SAQ_mul_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:07:07.202824+00:00
-- url     : https://prove2.me/theorems/c99d36de-186e-5030-b693-8dabf039cc8c
-- title:
--   Plane SA: SAQ mul mem
-- statement:
--   The Plane SA construction uses the SAQ mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StrongApproxClosureMul.lean#L9-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StrongApproxClosureMul.lean#L9-L34

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_09.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StrongApproxClosureMul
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA

theorem GlobalTheory.CompanionTheory.PlaneSA.SAQ_mul_mem {F : Type} [Field F] [NumberField F] {d β : F} {s : Pl F}
    {x y : Q d β (AF F)} (hx : x ∈ SAQ d β s) (hy : y ∈ SAQ d β s) : x * y ∈ SAQ d β s := by sorry
