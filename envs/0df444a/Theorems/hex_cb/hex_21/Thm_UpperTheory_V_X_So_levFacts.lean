-- Prove2me | Theorems.hex_cb.hex_21.Thm_UpperTheory_V_X_So_levFacts
-- name    : UpperTheory.V.X.So.levFacts
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:44:17.080133+00:00
-- url     : https://prove2.me/theorems/cb2179d1-a11c-54df-b831-77466847deca
-- title:
--   So: lev Facts
-- statement:
--   The So construction uses the lev Facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/SoLevFacts.lean#L15-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/SoLevFacts.lean#L15-L70

import Definitions.hex_7d.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoDefs
import Definitions.hex_3e.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoCardLen
import Definitions.hex_0f.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_DvrFacts
import Definitions.hex_8b.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoLevFacts
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.X

theorem UpperTheory.V.X.So.levFacts :
    ∀ (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] (a : O), a ≠ 0 → ∀ (M : Type) [AddCommGroup M] [Module O M], Nonempty (M ≃ₗ[O] (O ⧸ Ideal.span {a})) → Finite M ∧ (∃ r : ℕ, 0 < r ∧ ∀ m : M, (l ^ r) • m = 0) ∧ ∀ d : O, d ≠ 0 → Nat.card {m : M // d • m = 0} ≤ Nat.card (O ⧸ Ideal.span {d}) := by sorry
