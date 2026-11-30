-- Prove2me | Theorems.hex_6f.hex_f4.Thm_DiscreteGroups_sglob_Stick_exists_powResChar
-- name    : DiscreteGroups.sglob.Stick.exists_powResChar
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:36:25.94357+00:00
-- url     : https://prove2.me/theorems/6ff4a8cb-6023-5193-a37f-3aad31d6f2fb
-- title:
--   Stick: exists pow Res Char
-- statement:
--   The Stick construction uses the exists pow Res Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickTeich.lean#L70-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickTeich.lean#L70-L119

import Definitions.hex_37.hex_33.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDefs
import Definitions.hex_ac.hex_2c.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickTeich
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.Stick
open NumberField IsDedekindDomain nonZeroDivisors
universe u

theorem DiscreteGroups.sglob.Stick.exists_powResChar {A : Type*} [CommRing A] [IsDomain A] (P : Ideal A) [P.IsPrime]
    {k : Type*} [Field k] [Fintype k] (ι : k →+* A ⧸ P) {n : ℕ} (hn : n ∣ Fintype.card k - 1)
    {μ : A} (hμ : IsPrimitiveRoot μ n) :
    ∃ ρ : MulChar k A,
      (∀ x, Ideal.Quotient.mk P (ρ x) = ι x ^ ((Fintype.card k - 1) / n)) ∧ ρ ^ n = 1 := by sorry
