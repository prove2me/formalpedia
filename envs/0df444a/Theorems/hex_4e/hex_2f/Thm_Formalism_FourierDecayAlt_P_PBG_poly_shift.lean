-- Prove2me | Theorems.hex_4e.hex_2f.Thm_Formalism_FourierDecayAlt_P_PBG_poly_shift
-- name    : Formalism.FourierDecayAlt.P.PBG.poly_shift
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T18:10:33.696655+00:00
-- url     : https://prove2.me/theorems/4e2f1136-34f4-55c4-90eb-6f4179218f56
-- title:
--   PBG: poly shift
-- statement:
--   The PBG construction uses the poly shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBGSlice.lean#L71-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBGSlice.lean#L71-L102

import Definitions.hex_f2.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGDegW
import Definitions.hex_11.hex_93.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGInt
import Definitions.hex_47.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceCompactSupportCoefficient
import Definitions.hex_80.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGSlice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants

theorem Formalism.FourierDecayAlt.P.PBG.poly_shift {E : Type} [AddCommGroup E] [Module ℂ E] (d : ℕ) (c : Fin (d + 1) → E) (δ : ℂ) :
    ∃ c' : Fin (d + 1) → E, c' (Fin.last d) = c (Fin.last d) ∧
      ∀ t : ℂ, ∑ l : Fin (d + 1), (t + δ) ^ (l : ℕ) • c l = ∑ m : Fin (d + 1), t ^ (m : ℕ) • c' m := by sorry
