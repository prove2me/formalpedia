-- Prove2me | Theorems.hex_cc.hex_ab.Thm_GlobalTheory_T_freeBallCentre_interpolation_detWeight_smallSignature
-- name    : GlobalTheory.T.freeBallCentre_interpolation_detWeight_smallSignature
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T13:04:13.448635+00:00
-- url     : https://prove2.me/theorems/ccab4ae6-a382-5604-8ee4-9b64c5b25cda
-- title:
--   T: free Ball Centre interpolation det Weight small Signature
-- statement:
--   The T construction uses the free Ball Centre interpolation det Weight small Signature property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FreeBallCentreInterpolationDetWeightSmallSignatuStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FreeBallCentreInterpolationDetWeightSmallSignatuStatement.lean#L9-L10

import Mathlib
import Definitions.hex_fa.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeBallCentreInterpolationDetWeightSmallSignatu
import Mathlib
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_c0.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_SmallUnipotentElements
import Definitions.hex_5d.hex_05.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_FreeBallIffOfDimXEqZero
import Definitions.hex_3a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeBallCentreInterpolationDetWeightSmallSignatuStatement
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds GlobalTheory.ShareOn
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.freeBallCentre_interpolation_detWeight_smallSignature : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r), (∀ la, ∀ γ ∈ X.Γ, X.χ la γ = 1) → ∀ (G : Subgroup (GL (Fin r) E)) (x0 : Frame X.Ψ r), IsOrth X x0 → GlobalTheory.Up.FreeBall X G x0 (1 / (49 * (r : ℝ) ^ 2)) → 0 < X.p0 → X.p0 < r → X.p0 * (r - X.p0) ≤ 3 → ∀ s : ℕ, Even s → 2 * r + 50 * r ^ 2 * (X.Ψ.card * (X.p0 * (r - X.p0))) + 1 ≤ s → ∃ P ∈ X.SS (deMul X.Ψ r X.p0 s), P x0 ≠ 0 ∧ ∀ γ ∈ G, γ ∉ X.Γ → P (lact γ x0) = 0 := by sorry
