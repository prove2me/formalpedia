-- Prove2me | Theorems.hex_c4.hex_4b.Thm_Formalism_FourierDecayAlt_P_JCx4_ma_op_sum
-- name    : Formalism.FourierDecayAlt.P.JCx4.ma_op_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T15:44:23.72015+00:00
-- url     : https://prove2.me/theorems/c44b8c0d-f121-57c7-9cae-40705faab293
-- title:
--   JCx4: ma op sum
-- statement:
--   The JCx4 construction uses the ma op sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PositiveDensityModerateGrowth.lean#L136-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PositiveDensityModerateGrowth.lean#L136-L145

import Definitions.hex_56.hex_52.Def_Formalism_HermitianCurvature_StatementJC
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_1b.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveDensityModerateGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.JCx4
open Formalism.FourierDecayAlt.P.BetaSesquilinearity Formalism.FourierDecayAlt.P.JCx2
variable {k r : ℕ} (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable {Wp Wq}

theorem Formalism.FourierDecayAlt.P.JCx4.ma_op_sum {d o : ℕ} {ι : Type*} (s : Finset ι)
    (Θ : ι → (Mat k r → (Wq →L[ℂ] Wp)) → Mat k r → (Wq →L[ℂ] Wp))
    (h : ∀ i ∈ s, maOp Wp Wq d o (Θ i)) : maOp Wp Wq d o (fun F g => ∑ i ∈ s, Θ i F g) := by sorry
