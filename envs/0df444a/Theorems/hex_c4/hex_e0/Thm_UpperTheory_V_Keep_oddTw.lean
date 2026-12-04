-- Prove2me | Theorems.hex_c4.hex_e0.Thm_UpperTheory_V_Keep_oddTw
-- name    : UpperTheory.V.Keep.oddTw
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:03:54.966831+00:00
-- url     : https://prove2.me/theorems/c4e0f01b-b88b-50ec-8822-2d65c59e187e
-- title:
--   Keep: odd Tw
-- statement:
--   The Keep construction uses the odd Tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/UpperTriangularPlaces/SafeUGap.lean#L21-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/UpperTriangularPlaces/SafeUGap.lean#L21-L21

import Definitions.hex_99.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BlochKatoSelmerVanishes
import Definitions.hex_b8.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_UpperTriangularPlaces_SafeUGap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp UpperTheory.V.Af
open UpperTheory UpperTheory.V UpperTheory.V.Keep
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] {n : ℕ}
variable [IsAlgClosure F Ω] {l : ℕ} [Fact l.Prime] {M : ℕ} {m : Fin n → ℤ} {r : G F Ω →* GL (Fin n) (Qbar l)}

theorem UpperTheory.V.Keep.oddTw (μ : G F Ω →* (Qbar l)ˣ) (h : OddU l r) : OddU l (tw r μ) := by sorry
