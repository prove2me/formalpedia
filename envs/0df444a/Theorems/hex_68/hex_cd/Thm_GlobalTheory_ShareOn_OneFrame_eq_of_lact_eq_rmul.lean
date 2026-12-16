-- Prove2me | Theorems.hex_68.hex_cd.Thm_GlobalTheory_ShareOn_OneFrame_eq_of_lact_eq_rmul
-- name    : GlobalTheory.ShareOn.OneFrame.eq_of_lact_eq_rmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:39:04.402485+00:00
-- url     : https://prove2.me/theorems/68cd826e-2f78-546f-b6ea-adc6126fe695
-- title:
--   One Frame: eq of lact eq rmul
-- statement:
--   The One Frame construction uses the eq of lact eq rmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTransportIdentityOfMemComponentGroup.lean#L89-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTransportIdentityOfMemComponentGroup.lean#L89-L99

import Mathlib
import Definitions.hex_97.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransp
import Definitions.hex_e3.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTransporterMovesFrameReadsInverse
import Definitions.hex_98.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniqueUpToTargetGroup
import Definitions.hex_b5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdentityTransportsComponentToItself
import Definitions.hex_c9.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransportIdentityOfMemComponentGroup
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShareOn GlobalTheory.ShareOn.OneFrame
open NumberField ReciprocityTheory.ChartRestriction.G.FD
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.ShareOn.OneFrame.eq_of_lact_eq_rmul (X : Data E r) {g a : GL (Fin r) E} (hg : g ∈ X.Γ) (ha : a ∈ X.Γ) {x b : Frame X.Ψ r}
    (hx : x ∈ X.dom) (hb : b ∈ Bor X.Ψ r) (e : lact g x = rmul (lact a x) b) : g = a := by sorry
