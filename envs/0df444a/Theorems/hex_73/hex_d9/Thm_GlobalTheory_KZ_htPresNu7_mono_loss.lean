-- Prove2me | Theorems.hex_73.hex_d9.Thm_GlobalTheory_KZ_htPresNu7_mono_loss
-- name    : GlobalTheory.KZ.htPresNu7_mono_loss
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T15:14:03.430836+00:00
-- url     : https://prove2.me/theorems/73d9fa68-920a-5617-bbf9-8550dc1ae663
-- title:
--   KZ: ht Pres Nu7 mono loss
-- statement:
--   The KZ construction uses the ht Pres Nu7 mono loss property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HtPresNu7MonoLoss.lean#L10-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HtPresNu7MonoLoss.lean#L10-L68

import Mathlib
import Definitions.hex_53.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTPresNuOfPolys
import Definitions.hex_bf.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IwSys2
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_a8.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HtPresNu7MonoLoss
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ
open scoped Matrix
open GlobalTheory GlobalTheory.KZ

theorem GlobalTheory.KZ.htPresNu7_mono_loss : ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (A : ValuationSubring Ω) (c : Coef l)
  (Z : ∀ r : ℕ, G ℚ Ω → (ZMod (l ^ r))ˣ → Qbar l) (m c₂ c' : ℕ) (ζ : Ω) (ι : Type) [Fintype ι] (P : ι → Polynomial Ω) (o : ι → Qbar l),
  HTPresNuOfPolys A c m c₂ Z ζ P o → c₂ ≤ c' → HTPresNuOfPolys A c m c' Z ζ P o := by sorry
