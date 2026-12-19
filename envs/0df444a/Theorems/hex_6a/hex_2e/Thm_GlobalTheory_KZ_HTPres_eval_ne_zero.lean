-- Prove2me | Theorems.hex_6a.hex_2e.Thm_GlobalTheory_KZ_HTPres_eval_ne_zero
-- name    : GlobalTheory.KZ.HTPres.eval_ne_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T14:48:41.610095+00:00
-- url     : https://prove2.me/theorems/6a2e22fc-0f03-536f-a97b-40ae837e103c
-- title:
--   HTPres: eval ne zero
-- statement:
--   The HTPres construction uses the eval ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/MapEvalOfFixCoeff.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/MapEvalOfFixCoeff.lean#L12-L14

import Mathlib
import Definitions.hex_92.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTLawAt
import Definitions.hex_1c.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MapEvalOfFixCoeff
import Theorems.hex_24.hex_9a.Thm_Formalism_MainNotions_LatticeVariant_Pack_eval

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 PowerSeries
open GlobalTheory GlobalTheory.KZ
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.KZ.HTPres.eval_ne_zero {A : ValuationSubring Ω} {c : Coef l} {m : ℕ} {Z : ∀ r : ℕ, G ℚ Ω → (ZMod (l ^ r))ˣ → Qbar l} {ζ : Ω}
    {ι : Type} [Fintype ι] {P : ι → Polynomial Ω} {o : ι → Qbar l} (h : HTPres A c m Z ζ P o) (i : ι) : (P i).eval ζ ≠ 0 := by sorry
