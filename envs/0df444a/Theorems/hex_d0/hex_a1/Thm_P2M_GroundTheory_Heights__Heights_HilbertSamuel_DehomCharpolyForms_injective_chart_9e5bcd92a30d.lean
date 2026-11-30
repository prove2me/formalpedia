-- Prove2me | Theorems.hex_d0.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_injective_chart_9e5bcd92a30d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_injective_chart_9e5bcd92a30d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:12:00.769131+00:00
-- url     : https://prove2.me/theorems/d0a17420-77c4-57f6-bf56-ed3897097d4e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Charpoly Forms injective chart 9e5bcd92a30d: P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Charpoly Forms injective chart 9e5bcd92a3
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Charpoly Forms injective chart 9e5bcd92a30d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Charpoly Forms injective chart 9e5bcd92a30d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PDehomCharpolyForms.lean#L61-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PDehomCharpolyForms.lean#L61-L80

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_injective_chart_9e5bcd92a30d {Ω : Type} [Field Ω] [CharZero Ω] {D : ℕ} {l : Fin (D + 1) → Ω}
    (hgen : ∀ (d : ℕ) (F : MvPolynomial (Fin (D + 1)) ℚ), F.IsHomogeneous d → aeval l F = 0 → F = 0)
    (k : Fin (D + 1)) :
    Function.Injective (aeval (R := ℚ) (fun i : {i // i ≠ k} => l i / l k)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«DehomCharpolyForms».«injective_chart» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_injective_chart_9e5bcd92a30d
