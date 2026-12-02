-- Prove2me | Theorems.hex_c0.hex_44.Thm_GlobalTheory_CompanionTheory_PlaneSA_GlobalTrace_aniso_of_not_sqNorm
-- name    : GlobalTheory.CompanionTheory.PlaneSA.GlobalTrace.aniso_of_not_sqNorm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:10:56.957378+00:00
-- url     : https://prove2.me/theorems/c0447eae-7784-5742-8b2d-9ce6416e812e
-- title:
--   Global Trace: aniso of not sq Norm
-- statement:
--   The Global Trace construction uses the aniso of not sq Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HassePrincipleNormTrace.lean#L48-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HassePrincipleNormTrace.lean#L48-L57

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_ce.hex_b4.Def_GroundTheory_AutomorphicForms_HermitianBinaryValues
import Definitions.hex_e3.hex_22.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HassePrincipleNormTrace
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open GroundTheory.Automorphic GroundTheory.Global
open scoped TensorProduct Quaternion
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.GlobalTrace

theorem GlobalTheory.CompanionTheory.PlaneSA.GlobalTrace.aniso_of_not_sqNorm {F : Type} [Field F] [CharZero F] {K : Type} [Field K] [Algebra F K]
    {d β : F} (hd0 : d ≠ 0) (h : ¬ SqNorm (algebraMap F K d) (algebraMap F K β)) :
    ∀ x : Q d β K, qn x = 0 → x = 0 := by sorry
