-- Prove2me | Theorems.hex_b9.hex_f3.Thm_GlobalTheory_IsoTower_exists_tower
-- name    : GlobalTheory.IsoTower.exists_tower
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:39:56.797357+00:00
-- url     : https://prove2.me/theorems/b9f36088-cd82-5605-918d-b9af4c6b7a50
-- title:
--   Iso Tower: exists tower
-- statement:
--   The Iso Tower construction uses the exists tower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsEventuallyCongr.lean#L43-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsEventuallyCongr.lean#L43-L84

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_41.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsEventuallyCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory
open GlobalTheory GlobalTheory.IsoTower

theorem GlobalTheory.IsoTower.exists_tower : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Geo.Tor.Host E) (D D' : Datum H), (∀ n : ℕ, 0 < n → ∃ f : D.La →ₗ[𝓞 E] D'.La, ((∀ a, (∃ e, f a = n • e) ↔ ∃ e, a = n • e) ∧ ∀ a', ∃ a e, a' = f a + n • e) ∧ ∀ a a', (n : ℤ) ∣ D'.EF (f a) (f a') - D.EF a a') → ∃ f : ℕ → D.La →ₗ[𝓞 E] D'.La, (∀ n m : ℕ, 0 < n → 0 < m → ∀ a, ∃ e, f (n * m) a = f n a + n • e) ∧ (∀ n : ℕ, 0 < n → (∀ a, (∃ e, f n a = n • e) ↔ ∃ e, a = n • e) ∧ ∀ a', ∃ a e, a' = f n a + n • e) ∧ (∀ n : ℕ, 0 < n → ∀ a a', (n : ℤ) ∣ D'.EF (f n a) (f n a') - D.EF a a') := by sorry
