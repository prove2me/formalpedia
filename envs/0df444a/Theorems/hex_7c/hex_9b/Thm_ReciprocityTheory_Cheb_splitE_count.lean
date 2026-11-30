-- Prove2me | Theorems.hex_7c.hex_9b.Thm_ReciprocityTheory_Cheb_splitE_count
-- name    : ReciprocityTheory.Cheb.splitE_count
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T10:49:07.107884+00:00
-- url     : https://prove2.me/theorems/7c9b9d3f-d3d8-44f3-bb46-403a7fb95914
-- title:
--   Cheb: split E count
-- statement:
--   The Cheb construction uses the split E count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/Chebotarev/SplitEA.lean#L138-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/Chebotarev/SplitEA.lean#L138-L175

import Definitions.hex_b6.hex_0c.Def_ReciprocityTheory_Chebotarev_SplitA
import Definitions.hex_c1.hex_b9.Def_ReciprocityTheory_Chebotarev_SplitD
import Definitions.hex_39.hex_b4.Def_ReciprocityTheory_Chebotarev_SplitEA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open ReciprocityTheory ReciprocityTheory.Cheb
noncomputable section
variable {E : Type} [Field E] [NumberField E] {l : ℕ} [Fact l.Prime]

theorem ReciprocityTheory.Cheb.splitE_count (hirr : Irreducible (Polynomial.cyclotomic l E)) (χ : DirichletCharacter ℂ l)
    (q : Prm E) (hl : ¬ l ∣ Nrm q) (hq : χ ((Nrm q : ℕ) : ZMod l) = 1)
    (K : IntermediateField E (CyclotomicField l E))
    (hK : ∀ x : K, ∀ σ ∈ splitEH hirr χ, σ (x : CyclotomicField l E) = x) :
    Module.finrank E K ≤ {P : Prm K | under P = q ∧ Nrm P = Nrm q}.ncard := by sorry
