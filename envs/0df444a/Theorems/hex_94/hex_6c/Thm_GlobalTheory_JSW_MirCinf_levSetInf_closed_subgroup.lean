-- Prove2me | Theorems.hex_94.hex_6c.Thm_GlobalTheory_JSW_MirCinf_levSetInf_closed_subgroup
-- name    : GlobalTheory.JSW.MirCinf.levSetInf_closed_subgroup
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:59:52.935974+00:00
-- url     : https://prove2.me/theorems/946cfd05-4a62-5f3b-9933-b8feb3f8622d
-- title:
--   Mir Cinf: lev Set Inf closed subgroup
-- statement:
--   The Mir Cinf construction uses the lev Set Inf closed subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanUnipotentTimesGLrSetClosedSubgroup.lean#L10-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanUnipotentTimesGLrSetClosedSubgroup.lean#L10-L32

import Mathlib
import Definitions.hex_df.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnMatInfOfIsUnit
import Definitions.hex_63.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentLowerRowsLeviSetClosedSubgroup
import Definitions.hex_dc.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanUnipotentTimesGLrSetClosedSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.JSW GlobalTheory.JSW.MirCinf MeasureTheory
open scoped FourierTransform ContDiff
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.MirCinf

theorem GlobalTheory.JSW.MirCinf.levSetInf_closed_subgroup : ∀ (E : Type) [Field E] [NumberField E] (n r : ℕ),
    (∀ g ∈ levSetInf E n r, ∀ h ∈ levSetInf E n r, g * h ∈ levSetInf E n r) ∧
    (∀ g ∈ levSetInf E n r, g⁻¹ ∈ levSetInf E n r) ∧
    (∀ u ∈ GlobalTheory.SmGL.unipB (Cinf E) (Fin n), u ∈ levSetInf E n r) ∧ IsClosed (levSetInf E n r) := by sorry
