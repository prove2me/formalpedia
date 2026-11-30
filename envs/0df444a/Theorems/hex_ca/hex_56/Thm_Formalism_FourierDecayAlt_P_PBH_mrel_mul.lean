-- Prove2me | Theorems.hex_ca.hex_56.Thm_Formalism_FourierDecayAlt_P_PBH_mrel_mul
-- name    : Formalism.FourierDecayAlt.P.PBH.mrel_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:29:10.333318+00:00
-- url     : https://prove2.me/theorems/ca56e028-ceed-5ffa-bc61-1e9432b4e008
-- title:
--   PBH: mrel mul
-- statement:
--   The PBH construction uses the mrel mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MrelConjTranspose.lean#L107-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MrelConjTranspose.lean#L107-L111

import Definitions.hex_9f.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftVectorZeroBlock
import Definitions.hex_3b.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MrelConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k ρ : ℕ}
variable {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
variable {T : V →ₗ[ℂ] V'}

theorem Formalism.FourierDecayAlt.P.PBH.mrel_mul {M N : Matrix (Fin 2) (Fin 2) (Pr V)} {M' N' : Matrix (Fin 2) (Fin 2) (Pr V')}
    (hM : MRel T M M') (hN : MRel T N N') : MRel T (M * N) (M' * N') := by sorry
