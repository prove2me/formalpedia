-- Prove2me | Theorems.hex_92.hex_4f.Thm_GlobalTheory_Ord2_CupCob_om_mem
-- name    : GlobalTheory.Ord2.CupCob.om_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T11:53:53.308838+00:00
-- url     : https://prove2.me/theorems/924ffd04-0410-579a-b38b-a8b348d147f4
-- title:
--   Cup Cob: om mem
-- statement:
--   The Cup Cob construction uses the om mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CupProductCoboundaryMod.lean#L71-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CupProductCoboundaryMod.lean#L71-L72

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

theorem GlobalTheory.Ord2.CupCob.om_mem (c : Coef l) (p q : Fin 2 → Qbar l) (hp : ∀ i, p i ∈ c.O) (hq : ∀ i, q i ∈ c.O) : om p q ∈ c.O := by sorry
