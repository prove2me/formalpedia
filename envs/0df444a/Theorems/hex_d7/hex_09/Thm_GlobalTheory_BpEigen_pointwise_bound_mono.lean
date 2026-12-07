-- Prove2me | Theorems.hex_d7.hex_09.Thm_GlobalTheory_BpEigen_pointwise_bound_mono
-- name    : GlobalTheory.BpEigen.pointwise_bound_mono
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:11:30.832644+00:00
-- url     : https://prove2.me/theorems/d709674e-24ea-5f2b-b8a7-d40740d3573d
-- title:
--   Bp Eigen: pointwise bound mono
-- statement:
--   The Bp Eigen construction uses the pointwise bound mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/PointwiseBoundCapelliEigenfunction.lean#L14-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/PointwiseBoundCapelliEigenfunction.lean#L14-L23

import Mathlib
import Definitions.hex_03.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Jets_SupWOfSup
import Definitions.hex_d9.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_BesselIntegrals_BesselXiIntegrable
import Definitions.hex_0a.hex_0d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Cut_BPEq
import Definitions.hex_3f.hex_22.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimENF
import Definitions.hex_e5.hex_cb.Def_Formalism_HermitianCurvature_HerGenC
import Definitions.hex_07.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TopDensityCutoffDominatedOfHCXiStatement
import Definitions.hex_a0.hex_98.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliEigenfunctionPointwiseBoundOfDifferentTypStatement
import Definitions.hex_d2.hex_42.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliEigenfunctionPointwiseBoundOfEqualTypesStatement
import Definitions.hex_cb.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PointwiseBoundCapelliEigenfunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BpJoin Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP2 Formalism.FourierDecayAlt.P.CutBPEq Formalism.QuantumDeterminants
open GlobalTheory GlobalTheory.BpEigen

theorem GlobalTheory.BpEigen.pointwise_bound_mono {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
    {p : KB.Pl P Wp Wq} {f : B.Mat P.k P.r → (Wq →L[ℂ] Wp)} {b C C' : ℝ} {n₀ p₀ : ℕ}
    (hb : 1 ≤ b) (hC : C ≤ C') (h : TBB.ThmBpAt p f b C n₀ p₀) : TBB.ThmBpAt p f b C' n₀ p₀ := by sorry
