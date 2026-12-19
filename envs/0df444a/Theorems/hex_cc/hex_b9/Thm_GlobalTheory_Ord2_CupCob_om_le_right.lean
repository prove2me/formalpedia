-- Prove2me | Theorems.hex_cc.hex_b9.Thm_GlobalTheory_Ord2_CupCob_om_le_right
-- name    : GlobalTheory.Ord2.CupCob.om_le_right
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T11:36:02.826263+00:00
-- url     : https://prove2.me/theorems/ccb9303a-0f2e-5bd1-9801-146cee7738f7
-- title:
--   Cup Cob: om le right
-- statement:
--   The Cup Cob construction uses the om le right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CupProductCoboundaryMod.lean#L93-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CupProductCoboundaryMod.lean#L93-L96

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

theorem GlobalTheory.Ord2.CupCob.om_le_right {L : ℝ} (p q : Fin 2 → Qbar l) (hp : ∀ i, ‖p i‖ ≤ 1) (hq : ∀ i, ‖q i‖ ≤ L) :
    ‖om p q‖ ≤ L := by sorry
