-- Prove2me | Theorems.hex_7f.hex_38.Thm_Formalism_FourierDecayAlt_P_JCx4_md_glue
-- name    : Formalism.FourierDecayAlt.P.JCx4.md_glue
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T16:46:30.561839+00:00
-- url     : https://prove2.me/theorems/7f385a62-43d5-5af3-bda7-f7147a43e74a
-- title:
--   JCx4: md glue
-- statement:
--   The JCx4 construction uses the md glue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PositiveDensityModerateGrowth.lean#L871-L913
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PositiveDensityModerateGrowth.lean#L871-L913

import Definitions.hex_56.hex_52.Def_Formalism_HermitianCurvature_StatementJC
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_1b.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveDensityModerateGrowth
import Theorems.hex_9f.hex_89.Thm_Formalism_FourierDecayAlt_P_Ux11_loc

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

theorem Formalism.FourierDecayAlt.P.JCx4.md_glue {V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ∞) (K S : Set V) (hK : IsCompact K) (x : V → E) (Q : V → Prop)
    (loc : ∀ g₀ ∈ K, ∃ U : Set V, ∃ f : V → E, IsOpen U ∧ g₀ ∈ U ∧ ContDiffOn ℝ (n : WithTop ℕ∞) f U ∧
      (∀ g ∈ U, g ∈ S → x g = f g) ∧ ∀ g ∈ U, f g ≠ 0 → Q g) :
    ∃ X : V → E, ContDiff ℝ (n : WithTop ℕ∞) X ∧ (∀ g ∈ K, g ∈ S → X g = x g) ∧ ∀ g, X g ≠ 0 → Q g := by sorry
