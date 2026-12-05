-- Prove2me | Theorems.hex_a2.hex_89.Thm_P2M_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_gaXi_cont__52c16cb7a92b
-- name    : P2M_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_gaXi_cont__52c16cb7a92b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:47:49.787242+00:00
-- url     : https://prove2.me/theorems/a2891dd2-7a12-591d-8760-66a97e527020
-- title:
--   P2 M Formalism Fourier Decay Alt P Left Fubini Lemmas ga Xi cont  52c16cb7a92b: P2 M Formalism Fourier Decay Alt P Left Fubini Lemmas ga Xi cont  52c16cb7a92b
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Left Fubini Lemmas ga Xi cont  52c16cb7a92b construction uses the P2 M Formalism Fourier Decay Alt P Left Fubini Lemmas ga Xi cont  52c16cb7a92b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AestronglyMeasurableGermIntegrand.lean#L149-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AestronglyMeasurableGermIntegrand.lean#L149-L154

import Definitions.hex_1d.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerBZero
import Definitions.hex_7b.hex_18.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbeddedGroupMeasurePreserving
import Definitions.hex_a5.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralConvergesAbs
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_3a.hex_c0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AestronglyMeasurableGermIntegrand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LeftFubiniLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k p ρ : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]

theorem P2M_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_gaXi_cont__52c16cb7a92b (σ : Equiv.Perm (Fin p)) (d : Fin p → ℂ) (Z : G.Mat 0) (γ : B.Mat k ρ) :
    Continuous (fun ξ : U.Xi k p 0 ρ σ => U.gaXi k ρ σ d ξ Z γ) := by sorry

alias «Formalism».«FourierDecayAlt».«P».«LeftFubiniLemmas».«gaXi_contξ» := P2M_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_gaXi_cont__52c16cb7a92b
