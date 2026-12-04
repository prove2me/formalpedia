-- Prove2me | Theorems.hex_d6.hex_55.Thm_Formalism_FourierDecayAlt_P_PBL_quad_mix
-- name    : Formalism.FourierDecayAlt.P.PBL.quad_mix
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:49:46.900594+00:00
-- url     : https://prove2.me/theorems/d655afa2-82e6-517b-812f-fe449097d49e
-- title:
--   PBL: quad mix
-- statement:
--   The PBL construction uses the quad mix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BlockOfChoices.lean#L72-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BlockOfChoices.lean#L72-L85

import Definitions.hex_11.hex_60.Def_Formalism_HermitianCurvature_StatementKB
import Definitions.hex_73.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockOfCauchySchwarz
import Definitions.hex_e6.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGWave
import Definitions.hex_1f.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockOfChoices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBL
open Formalism.FourierDecayAlt Finset
open scoped ComplexConjugate ComplexOrder
noncomputable section

theorem Formalism.FourierDecayAlt.P.PBL.quad_mix {α N : Type} [Fintype N] (Y : Finset α) (A : N → α → α → ℂ) (θ : N → ℝ) (M : ℂ) (c d : α → ℂ) :
    ∑ p ∈ Y, ∑ q ∈ Y, c p * conj (d q) * (M * ∑ n, (θ n : ℂ) * A n p q) =
      M * ∑ n, (θ n : ℂ) * ∑ p ∈ Y, ∑ q ∈ Y, c p * conj (d q) * A n p q := by sorry
