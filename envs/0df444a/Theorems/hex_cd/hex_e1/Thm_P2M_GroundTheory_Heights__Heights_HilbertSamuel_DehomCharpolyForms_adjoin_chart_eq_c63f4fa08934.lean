-- Prove2me | Theorems.hex_cd.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_adjoin_chart_eq_c63f4fa08934
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_adjoin_chart_eq_c63f4fa08934
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:32:25.718562+00:00
-- url     : https://prove2.me/theorems/cde1591f-01bd-5375-b1e0-07ecd749e288
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Charpoly Forms adjoin chart eq c63f4fa08934: P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Charpoly Forms adjoin chart eq c63f4fa089
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Charpoly Forms adjoin chart eq c63f4fa08934 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Charpoly Forms adjoin chart eq c63f4fa08934 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PDehomCharpolyForms.lean#L103-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PDehomCharpolyForms.lean#L103-L116

import Mathlib
import Definitions.hex_0e.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsDehomCharpolyForms
import Definitions.hex_aa.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullFormsGeneric
import Definitions.hex_ba.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PDehomCharpolyForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.DehomCharpolyForms

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_adjoin_chart_eq_c63f4fa08934 {Ω : Type} [Field Ω] [CharZero Ω] {D : ℕ} {l : Fin (D + 1) → Ω} (hl : ∀ k, l k ≠ 0)
    (k : Fin (D + 1)) :
    Algebra.adjoin ℚ (Set.range fun i : {i // i ≠ k} => l i / l k) =
      Algebra.adjoin ℚ (Set.range fun i => l i / l k) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«DehomCharpolyForms».«adjoin_chart_eq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_adjoin_chart_eq_c63f4fa08934
