-- Prove2me | Theorems.hex_72.hex_14.Thm_Formalism_FourierDecayAlt_P_ParameterFamilyAlgebra_one_mem_OmX
-- name    : Formalism.FourierDecayAlt.P.ParameterFamilyAlgebra.one_mem_OmX
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:07:11.720268+00:00
-- url     : https://prove2.me/theorems/7214e6fe-97a7-5252-96ca-9406e64e5388
-- title:
--   Parameter Family Algebra: one mem Om X
-- statement:
--   The Parameter Family Algebra construction uses the one mem Om X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GoodAlt.lean#L22-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GoodAlt.lean#L22-L22

import Definitions.hex_f6.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothGOfSf
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_4f.hex_cc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GoodAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.ParameterFamilyAlgebra
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k ρ : ℕ} {z z' : Fin (2 * ρ + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] {π : Q.Mx k ρ → (Wp →L[ℂ] Wp)}
  {π' : Q.Mx k ρ → (Wq →L[ℂ] Wq)}

theorem Formalism.FourierDecayAlt.P.ParameterFamilyAlgebra.one_mem_OmX : (fun _ => (1 : ℂ)) ∈ OmX ρ := by sorry
