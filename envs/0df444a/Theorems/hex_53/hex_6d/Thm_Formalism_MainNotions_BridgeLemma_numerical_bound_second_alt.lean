-- Prove2me | Theorems.hex_53.hex_6d.Thm_Formalism_MainNotions_BridgeLemma_numerical_bound_second_alt
-- name    : Formalism.MainNotions.BridgeLemma.numerical_bound_second_alt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:58:26.082617+00:00
-- url     : https://prove2.me/theorems/536d5dc5-0384-5697-aca0-10bb522c3ce4
-- title:
--   Bridge Lemma: numerical bound second alt
-- statement:
--   The Bridge Lemma construction uses the numerical bound second alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/StandardHypothesesOfScaleHyp.lean#L521-L530
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/StandardHypothesesOfScaleHyp.lean#L521-L530

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_4c.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_StandardHypothesesOfScaleHyp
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.S.Bridge Formalism.QuantumDeterminants

theorem Formalism.MainNotions.BridgeLemma.numerical_bound_second_alt (Cs' Cl m k n : ℝ) (hm8 : 8 ≤ m) (hmk : m ≤ k) (hs' : |Cs'| ≤ m) (hCl : 8 ≤ Cl)
    (hn0 : 0 ≤ n) : Cs' * k * m ^ 3 ≤ Cl * k * m ^ 4 + n * m ^ 10 := by sorry
