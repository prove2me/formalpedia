-- Prove2me | Theorems.hex_d9.hex_7f.Thm_Formalism_MainNotions_BridgeLemma_f_le_k
-- name    : Formalism.MainNotions.BridgeLemma.f_le_k
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:56:20.407375+00:00
-- url     : https://prove2.me/theorems/d97f1408-14fc-51b8-89b4-a2833f646f76
-- title:
--   Bridge Lemma: f le k
-- statement:
--   The Bridge Lemma construction uses the f le k property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/ProductLValuesPolynomialBound.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/ProductLValuesPolynomialBound.lean#L12-L14

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_c5.hex_d3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ProductLValuesPolynomialBound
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Bridge
variable {eps : ℝ}

theorem Formalism.MainNotions.BridgeLemma.f_le_k (D : D7) : (D.R.f : ℝ) ≤ D.R.k := by sorry
