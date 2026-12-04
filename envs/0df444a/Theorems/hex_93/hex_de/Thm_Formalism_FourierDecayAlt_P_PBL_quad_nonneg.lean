-- Prove2me | Theorems.hex_93.hex_de.Thm_Formalism_FourierDecayAlt_P_PBL_quad_nonneg
-- name    : Formalism.FourierDecayAlt.P.PBL.quad_nonneg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T15:55:47.48015+00:00
-- url     : https://prove2.me/theorems/93defd22-6af1-556f-bedd-8989c0ecceb5
-- title:
--   PBL: quad nonneg
-- statement:
--   The PBL construction uses the quad nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BlockOfChoices.lean#L87-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BlockOfChoices.lean#L87-L96

import Definitions.hex_11.hex_60.Def_Formalism_HermitianCurvature_StatementKB
import Definitions.hex_73.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockOfCauchySchwarz
import Definitions.hex_e6.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGWave
import Definitions.hex_1f.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockOfChoices
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk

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

theorem Formalism.FourierDecayAlt.P.PBL.quad_nonneg {α : Type} {Y : Finset α} {k : α → α → ℂ} (hk : TB.PSDOn Y k) (c : α → ℂ) :
    0 ≤ (∑ p ∈ Y, ∑ q ∈ Y, c p * conj (c q) * k p q).re := by sorry
