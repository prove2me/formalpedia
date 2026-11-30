-- Prove2me | Theorems.hex_bd.hex_a9.Thm_Formalism_MainNotions_BridgeLemma_m_le_k
-- name    : Formalism.MainNotions.BridgeLemma.m_le_k
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T07:00:44.022454+00:00
-- url     : https://prove2.me/theorems/bda9b916-fc4c-4cd6-a051-ed8667a81eae
-- title:
--   Bridge Lemma: m le k
-- statement:
--   The Bridge Lemma construction uses the m le k property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/OwnEvIntro.lean#L60-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/OwnEvIntro.lean#L60-L62

import Definitions.hex_0d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeSCSCl
import Definitions.hex_60.hex_07.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CntPartners
import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
variable {eps : ℝ} (Fm : FamP eps)

theorem Formalism.MainNotions.BridgeLemma.m_le_k (D : D7) : (D.R.m : ℝ) ≤ D.R.k := by sorry
