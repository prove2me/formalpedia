-- Prove2me | Theorems.hex_9a.hex_3a.Thm_DiscreteGroups_sglob_LConv_alt_std_eq_zero
-- name    : DiscreteGroups.sglob.LConv.alt_std_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:20:25.915132+00:00
-- url     : https://prove2.me/theorems/9a3a5444-597c-544c-8de2-10e388815f8e
-- title:
--   LConv: alt std eq zero
-- statement:
--   The LConv construction uses the alt std eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvAltA.lean#L9-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvAltA.lean#L9-L21

import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_a7.hex_75.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvAltA
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv

theorem DiscreteGroups.sglob.LConv.alt_std_eq_zero {A : Type} [Ring A] [Algebra ℂ A] [Module.Finite ℂ A] {M : ℕ}
    (hM : Module.finrank ℂ A < M) (b : Fin M → A) :
    ∑ σ : Equiv.Perm (Fin M), ((Equiv.Perm.sign σ : ℤ) : ℂ) • (List.ofFn fun i => b (σ i)).prod = 0 := by sorry
