-- Prove2me | Theorems.hex_c3.hex_ee.Thm_Formalism_MainNotions_BridgeLemma_prod_Icc_eq_fin
-- name    : Formalism.MainNotions.BridgeLemma.prod_Icc_eq_fin
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:59:21.776676+00:00
-- url     : https://prove2.me/theorems/c3eea68c-fdea-5916-a1ec-97aea6a5b22f
-- title:
--   Bridge Lemma: prod Icc eq fin
-- statement:
--   The Bridge Lemma construction uses the prod Icc eq fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CfgTopFalseIff.lean#L185-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CfgTopFalseIff.lean#L185-L192

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_1c.hex_96.Def_Formalism_HermitianCurvature_StatementSz
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Finset

theorem Formalism.MainNotions.BridgeLemma.prod_Icc_eq_fin (p : ℕ) (F : ℕ → ℝ) : ∏ i ∈ Icc 1 p, F i = ∏ a : Fin p, F (a.1 + 1) := by sorry
