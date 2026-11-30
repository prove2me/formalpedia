-- Prove2me | Theorems.hex_b0.hex_a1.Thm_GlobalTheory_TamOneGlob_card_quot_eq_of_surj
-- name    : GlobalTheory.TamOneGlob.card_quot_eq_of_surj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:00:13.759496+00:00
-- url     : https://prove2.me/theorems/b0a19923-4f27-5328-ad0a-9790dfdfa9d9
-- title:
--   Tam One Glob: card quot eq of surj
-- statement:
--   The Tam One Glob construction uses the card quot eq of surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocCountEqCardCongruenceQuotient.lean#L136-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocCountEqCardCongruenceQuotient.lean#L136-L147

import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_35.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCountEqCardCongruenceQuotient
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
noncomputable section
open GlobalTheory GlobalTheory.TamOneGlob
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)

theorem GlobalTheory.TamOneGlob.card_quot_eq_of_surj {α β : Type} (r : α → α → Prop) (s : β → β → Prop) (hs : Equivalence s) (f : α → β)
    (hf : Function.Surjective f) (h : ∀ a b, r a b ↔ s (f a) (f b)) : Nat.card (Quot r) = Nat.card (Quot s) := by sorry
