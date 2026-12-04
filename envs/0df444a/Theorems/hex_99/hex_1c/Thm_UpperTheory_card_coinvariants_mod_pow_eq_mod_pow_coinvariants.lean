-- Prove2me | Theorems.hex_99.hex_1c.Thm_UpperTheory_card_coinvariants_mod_pow_eq_mod_pow_coinvariants
-- name    : UpperTheory.card_coinvariants_mod_pow_eq_mod_pow_coinvariants
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T05:42:36.667505+00:00
-- url     : https://prove2.me/theorems/991c2861-36c5-591c-b0ab-6da456801026
-- title:
--   Upper Theory: card coinvariants mod pow eq mod pow coinvariants
-- statement:
--   The Upper Theory construction uses the card coinvariants mod pow eq mod pow coinvariants property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/CardCoinvariantsModPowEqModPowCoinvariants.lean#L6-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/CardCoinvariantsModPowEqModPowCoinvariants.lean#L6-L35

import Definitions.hex_7d.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TateDefs
import Definitions.hex_a6.hex_42.Def_ReciprocityTheory_GroupCohomology_ImportsAlt
import Definitions.hex_b6.hex_18.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_CardCoinvariantsModPowEqModPowCoinvariants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal TensorProduct Module UpperTheory.V.Loc Topology

theorem UpperTheory.card_coinvariants_mod_pow_eq_mod_pow_coinvariants :
    ∀ {l : ℕ} [Fact l.Prime] {G X : Type} [Group G] [AddCommGroup X] [Module ℤ_[l] X] (χ : G →* ℤ_[l]ˣ) (ρ : Representation ℤ_[l] G X) (m : ℕ), Nat.card ((X ⧸ lSub l X m) ⧸ coSub χ (redRep ρ m)) = Nat.card ((X ⧸ coSub χ ρ) ⧸ lSub l (X ⧸ coSub χ ρ) m) := by sorry
