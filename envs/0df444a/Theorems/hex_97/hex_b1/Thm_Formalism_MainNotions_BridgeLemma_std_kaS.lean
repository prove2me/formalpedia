-- Prove2me | Theorems.hex_97.hex_b1.Thm_Formalism_MainNotions_BridgeLemma_std_kaS
-- name    : Formalism.MainNotions.BridgeLemma.std_kaS
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:56:52.809516+00:00
-- url     : https://prove2.me/theorems/97b174f4-8f1e-5606-853d-cdd1b858fab2
-- title:
--   Bridge Lemma: std ka S
-- statement:
--   The Bridge Lemma construction uses the std ka S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/StandardHypothesesOfScaleHyp.lean#L301-L346
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/StandardHypothesesOfScaleHyp.lean#L301-L346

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

theorem Formalism.MainNotions.BridgeLemma.std_kaS (H : Cnt.Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0) (hCl : 8 ≤ Cl) :
    0 < kaS D ∧ kaS D ≤ 1 ∧ (kaS D)⁻¹ ≤ large₂.sc.b ^ (1 / 8 + 2 * Cg) := by sorry
