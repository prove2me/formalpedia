-- Prove2me | Theorems.hex_c3.hex_dd.Thm_Formalism_MainNotions_BridgeLemma_first_node_size_bounds
-- name    : Formalism.MainNotions.BridgeLemma.first_node_size_bounds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:15:42.995727+00:00
-- url     : https://prove2.me/theorems/c3dddb6f-4088-425c-a782-06638186e811
-- title:
--   Bridge Lemma: first node size bounds
-- statement:
--   The Bridge Lemma construction uses the first node size bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/StandardHypothesesOfScaleHyp.lean#L348-L357
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/StandardHypothesesOfScaleHyp.lean#L348-L357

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
variable {D : D7} {large₂ : SizeData₂ D} {C' Cl Cg cb Cu cT CT C0 : ℝ}

theorem Formalism.MainNotions.BridgeLemma.first_node_size_bounds (H : Cnt.Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0) (hCl : 8 ≤ Cl) (τ : D.what₂.Tau) :
    (D.R.k : ℝ) ^ 8 ≤ bOne D τ 1 ∧ bOne D τ 1 ≤ large₂.sc.b ^ (2 : ℝ) / 1 ∧ 2 * bOne D τ 1 ≤ 2 * large₂.sc.b ^ (2 : ℝ) := by sorry
