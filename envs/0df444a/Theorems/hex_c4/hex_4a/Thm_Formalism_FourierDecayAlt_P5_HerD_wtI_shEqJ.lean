-- Prove2me | Theorems.hex_c4.hex_4a.Thm_Formalism_FourierDecayAlt_P5_HerD_wtI_shEqJ
-- name    : Formalism.FourierDecayAlt.P5.HerD.wtI_shEqJ
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:47:06.170461+00:00
-- url     : https://prove2.me/theorems/c44acb29-cde2-5e96-995e-a244030f095b
-- title:
--   Her D: wt I sh Eq J
-- statement:
--   The Her D construction uses the wt I sh Eq J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DerivCombCongr.lean#L66-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DerivCombCongr.lean#L66-L71

import Definitions.hex_f9.hex_ed.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResidueSquareIntegrablePositiveRank
import Definitions.hex_04.hex_6f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivCombCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerD
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
variable {r : ℕ}

theorem Formalism.FourierDecayAlt.P5.HerD.wtI_shEqJ (i j : Fin (r + 1)) (jl : Fin (r - i + 1)) (hjl : jl.val + i.val = j.val) (c'' : Cf (r - i) (jl)) :
    wtI j (shEqJ i j jl hjl c'') = wtI (jl) c'' := by sorry
