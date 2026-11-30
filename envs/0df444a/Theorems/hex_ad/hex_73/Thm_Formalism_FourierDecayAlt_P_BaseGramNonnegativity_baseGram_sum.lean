-- Prove2me | Theorems.hex_ad.hex_73.Thm_Formalism_FourierDecayAlt_P_BaseGramNonnegativity_baseGram_sum
-- name    : Formalism.FourierDecayAlt.P.BaseGramNonnegativity.baseGram_sum
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T18:56:04.217795+00:00
-- url     : https://prove2.me/theorems/ad735117-5f59-40d4-bf1b-cf1e3b927c8d
-- title:
--   Base Gram Nonnegativity: base Gram sum
-- statement:
--   The Base Gram Nonnegativity construction uses the base Gram sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BlockEstimatesSumForm.lean#L31-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BlockEstimatesSumForm.lean#L31-L38

import Definitions.hex_68.hex_16.Def_Formalism_HermitianCurvature_LatticeHerglotzBound
import Definitions.hex_0a.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockEstimatesSumForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.BaseGramNonnegativity
open Formalism.FourierDecayAlt.crystallineComparison Formalism.FourierDecayAlt.TB
variable {E W : Type} [Field E] (D : Data E W)

theorem Formalism.FourierDecayAlt.P.BaseGramNonnegativity.baseGram_sum (ε : ℝ) (k : ℕ) (w : W) (Y : Finset (Pt E)) {ι : Type} (T : Finset ι)
    (κ : ι → Pt E → Pt E → ℂ) :
    D.N0 ε k w Y (fun h h' => ∑ t ∈ T, κ t h h') = ∑ t ∈ T, D.N0 ε k w Y (κ t) := by sorry
