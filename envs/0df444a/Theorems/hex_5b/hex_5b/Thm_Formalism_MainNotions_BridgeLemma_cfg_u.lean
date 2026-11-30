-- Prove2me | Theorems.hex_5b.hex_5b.Thm_Formalism_MainNotions_BridgeLemma_cfg_u
-- name    : Formalism.MainNotions.BridgeLemma.cfg_u
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T07:38:14.310048+00:00
-- url     : https://prove2.me/theorems/5b5b7e54-10c3-4358-b38d-a8aa23a89fa4
-- title:
--   Bridge Lemma: cfg u
-- statement:
--   The Bridge Lemma construction uses the cfg u property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CfgTopFalseIff.lean#L128-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CfgTopFalseIff.lean#L128-L158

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

theorem Formalism.MainNotions.BridgeLemma.cfg_u (D : D7) (u : D.what₂.Word) (τ : D.what₂.Tau)
    (h5 : ¬ IsTop D τ → uOne D u τ D.R.k = vOne D τ (D.R.k - 1) - 1 / 2)
    (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ D.R.k) :
    (cfgOf D τ).u (deOf D u) i = uOne D u τ i := by sorry
