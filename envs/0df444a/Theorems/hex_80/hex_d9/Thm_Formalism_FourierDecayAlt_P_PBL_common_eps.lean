-- Prove2me | Theorems.hex_80.hex_d9.Thm_Formalism_FourierDecayAlt_P_PBL_common_eps
-- name    : Formalism.FourierDecayAlt.P.PBL.common_eps
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T15:55:34.17767+00:00
-- url     : https://prove2.me/theorems/80d943c1-bd76-5256-8aab-9fae5a91b23a
-- title:
--   PBL: common eps
-- statement:
--   The PBL construction uses the common eps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BlockOfChoices.lean#L252-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BlockOfChoices.lean#L252-L259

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

theorem Formalism.FourierDecayAlt.P.PBL.common_eps {ι : Type} [Fintype ι] (Q : ι → ℝ → Prop) (hmono : ∀ i ε ε', Q i ε → 0 < ε' → ε' ≤ ε → Q i ε')
    (h : ∀ i, ∃ ε, 0 < ε ∧ Q i ε) : ∃ ε, 0 < ε ∧ ∀ i, Q i ε := by sorry
