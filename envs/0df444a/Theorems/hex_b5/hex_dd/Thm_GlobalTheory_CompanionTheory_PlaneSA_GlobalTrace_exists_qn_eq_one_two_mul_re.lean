-- Prove2me | Theorems.hex_b5.hex_dd.Thm_GlobalTheory_CompanionTheory_PlaneSA_GlobalTrace_exists_qn_eq_one_two_mul_re
-- name    : GlobalTheory.CompanionTheory.PlaneSA.GlobalTrace.exists_qn_eq_one_two_mul_re
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:10:57.428625+00:00
-- url     : https://prove2.me/theorems/b5ddf23f-b91d-5862-9af0-afc148ad1dcd
-- title:
--   Global Trace: exists qn eq one two mul re
-- statement:
--   The Global Trace construction uses the exists qn eq one two mul re property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HassePrincipleNormTrace.lean#L86-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HassePrincipleNormTrace.lean#L86-L145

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

theorem GlobalTheory.CompanionTheory.PlaneSA.GlobalTrace.exists_qn_eq_one_two_mul_re {F : Type} [Field F] [NumberField F] (d β t : F)
    (hF : ∀ x : Q d β F, qn x = 0 → x = 0)
    (hl : ∀ u : Pl F, (∀ x : Q d β (Kp u), qn x = 0 → x = 0) →
      ∀ r : Kp u, r ^ 2 ≠ algebraMap F (Kp u) (t ^ 2 - 4)) :
    ∃ x : Q d β F, qn x = 1 ∧ 2 * x.re = t := by sorry
