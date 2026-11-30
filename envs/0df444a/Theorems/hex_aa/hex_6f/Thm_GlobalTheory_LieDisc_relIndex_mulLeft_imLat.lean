-- Prove2me | Theorems.hex_aa.hex_6f.Thm_GlobalTheory_LieDisc_relIndex_mulLeft_imLat
-- name    : GlobalTheory.LieDisc.relIndex_mulLeft_imLat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:46:07.465419+00:00
-- url     : https://prove2.me/theorems/aa6f2eef-532a-4b19-9aac-942c5de15563
-- title:
--   Lie Disc: rel Index mul Left im Lat
-- statement:
--   The Lie Disc construction uses the rel Index mul Left im Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ImaginaryLatticeScalingIndex.lean#L113-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ImaginaryLatticeScalingIndex.lean#L113-L128

import Mathlib
import Definitions.hex_3c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemOfIsIntegral
import Definitions.hex_97.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImaginaryLatticeScalingIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.LieDisc
noncomputable section
open GlobalTheory.LieDisc.ImIndex

theorem GlobalTheory.LieDisc.relIndex_mulLeft_imLat : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ),
    Unr E → 1 ≤ r →
      (AddSubgroup.map (AddMonoidHom.mulLeft (r : E)) (imLat E)).relIndex (imLat E) = r ^ fdeg E := by sorry
