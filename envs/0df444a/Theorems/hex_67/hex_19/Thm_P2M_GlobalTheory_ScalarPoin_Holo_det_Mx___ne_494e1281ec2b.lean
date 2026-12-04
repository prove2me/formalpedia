-- Prove2me | Theorems.hex_67.hex_19.Thm_P2M_GlobalTheory_ScalarPoin_Holo_det_Mx___ne_494e1281ec2b
-- name    : P2M_GlobalTheory_ScalarPoin_Holo_det_Mx___ne_494e1281ec2b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:24:08.914686+00:00
-- url     : https://prove2.me/theorems/6719b3ad-c2a7-5bc0-b3b8-73f0c32864d0
-- title:
--   P2 M Global Theory Scalar Poin Holo det Mx   ne 494e1281ec2b: P2 M Global Theory Scalar Poin Holo det Mx   ne 494e1281ec2b
-- statement:
--   The P2 M Global Theory Scalar Poin Holo det Mx   ne 494e1281ec2b construction uses the P2 M Global Theory Scalar Poin Holo det Mx   ne 494e1281ec2b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ScalarPoincareDetRatioPowerDifferentiableOn.lean#L62-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ScalarPoincareDetRatioPowerDifferentiableOn.lean#L62-L77

import Mathlib
import Definitions.hex_e3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QSPow
import Definitions.hex_3a.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalarPoincareDetRatioPowerDifferentiableOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst GlobalTheory.ScalarPoin MeasureTheory
open GlobalTheory GlobalTheory.ScalarPoin GlobalTheory.ScalarPoin.Holo
open Matrix
open scoped ComplexOrder
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem P2M_GlobalTheory_ScalarPoin_Holo_det_Mx___ne_494e1281ec2b (X : Data E r) {x0 : Frame X.Ψ r} (ho : IsOrth X x0) {x : Frame X.Ψ r}
    (hx : x ∈ X.dom) (τ : X.Ψ) : (KU.Mx X x0 x τ).toBlocks₂₂.det ≠ 0 := by sorry

alias «GlobalTheory».«ScalarPoin».«Holo».«det_Mx₂₂_ne» := P2M_GlobalTheory_ScalarPoin_Holo_det_Mx___ne_494e1281ec2b
