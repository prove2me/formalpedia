-- Prove2me | Theorems.hex_d8.hex_51.Thm_UpperTheory_V_Ws_overFacts
-- name    : UpperTheory.V.Ws.overFacts
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:45:32.100919+00:00
-- url     : https://prove2.me/theorems/d8513abc-a0a0-519a-a308-d9cc54a764db
-- title:
--   Ws: over Facts
-- statement:
--   The Ws construction uses the over Facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/CompactIntegralFields/OverFacts.lean#L328-L548
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/CompactIntegralFields/OverFacts.lean#L328-L548

import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
import Definitions.hex_6b.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_FerreroWashington
import Definitions.hex_35.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_OverFacts
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
set_option maxHeartbeats 1000000
open UpperTheory.V.Ws.OvF

theorem UpperTheory.V.Ws.overFacts :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} (D : Raw Ω c), D.Good → ∀ (T T' : Tower D) (hT : T.Le T'), T.Fit → ∀ (k : Type) [Field k] (a : c.O →+* k), (∀ x ∈ maximalIdeal c.O, a x = 0) → ∀ (W W' : Finset ℕ) (s t : PD T.ι (G T.F Ω) k) (s' t' : PD T'.ι (G T'.F Ω) k),
      (T.fr W).IsRes a s → (T.fr W).IsRes a t → (T'.fr W').IsRes a s' → (T'.fr W').IsRes a t' → T.OverT hT s s' → T.OverT hT t t' →
      (s = t → s' = t') ∧ (∀ S, Supp S s.r → Supp S s'.r) ∧ (s.In nP → s'.In nP) ∧ (s.In nP → t.In nP → s.SamePs t → s'.SamePs t') ∧
        (Supp nM s.r → Supp nM t.r → s.SameAl t → s'.SameAl t') ∧ (Supp nP s.r → Ent s.r (-wPs) → Ent s'.r (-wPs)) ∧
        (Supp nM s.r → (Ent s.r (-wAl) → Ent s'.r (-wAl)) ∧ (Ent s.r (-wBe) → Ent s'.r (-wBe))) ∧
        ∀ (s₀ : PD Unit (G ℚ Ω) k) (g0 : G ℚ Ω), (frQ D T.pr g0).IsPair a s₀ → T.OverQ s₀ s → ∀ u, (T'.fr W').IsRes a u → T'.OverQ s₀ u → u = s' := by sorry
