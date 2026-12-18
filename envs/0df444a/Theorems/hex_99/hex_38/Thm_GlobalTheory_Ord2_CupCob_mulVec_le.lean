-- Prove2me | Theorems.hex_99.hex_38.Thm_GlobalTheory_Ord2_CupCob_mulVec_le
-- name    : GlobalTheory.Ord2.CupCob.mulVec_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T11:31:55.573909+00:00
-- url     : https://prove2.me/theorems/99387c02-df2d-5a01-99d0-f7532f4a8109
-- title:
--   Cup Cob: mul Vec le
-- statement:
--   The Cup Cob construction uses the mul Vec le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CupProductCoboundaryMod.lean#L81-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CupProductCoboundaryMod.lean#L81-L85

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_5a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormLeOneOfIsIntegralPadicInt
import Definitions.hex_51.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupProductCoboundaryMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.CupCob
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Ord2.CupCob.mulVec_le {L : ℝ} (M : Matrix (Fin 2) (Fin 2) (Qbar l)) (q : Fin 2 → Qbar l)
    (hM : ∀ i j, ‖M i j‖ ≤ 1) (hq : ∀ i, ‖q i‖ ≤ L) (i : Fin 2) : ‖(M *ᵥ q) i‖ ≤ L := by sorry
