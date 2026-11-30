-- Prove2me | Theorems.hex_85.hex_83.Thm_Formalism_MainNotions_BridgeLemma_std_position
-- name    : Formalism.MainNotions.BridgeLemma.std_position
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:01:22.530108+00:00
-- url     : https://prove2.me/theorems/85837323-e97e-5ed0-8909-901284a6fde7
-- title:
--   Bridge Lemma: std position
-- statement:
--   The Bridge Lemma construction uses the std position property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/StandardHypothesesOfScaleHyp.lean#L562-L576
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/StandardHypothesesOfScaleHyp.lean#L562-L576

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

theorem Formalism.MainNotions.BridgeLemma.std_position (H : Cnt.Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0) (w : D.what₂.Word) (τ : D.what₂.Tau) (X : ℝ)
    (hX : X ≤ 3 * (D.s.Del : ℝ)) : HasSeparatingGap (uS D w τ) (lamD D τ) X := by sorry
