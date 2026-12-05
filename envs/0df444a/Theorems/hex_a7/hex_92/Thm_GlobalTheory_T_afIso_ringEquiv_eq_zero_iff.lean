-- Prove2me | Theorems.hex_a7.hex_92.Thm_GlobalTheory_T_afIso_ringEquiv_eq_zero_iff
-- name    : GlobalTheory.T.afIso_ringEquiv_eq_zero_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:24:28.472086+00:00
-- url     : https://prove2.me/theorems/a792f24f-a255-535a-a36f-d9db7befaafb
-- title:
--   T: af Iso ring Equiv eq zero iff
-- statement:
--   The T construction uses the af Iso ring Equiv eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AfIsoEqZeroIffStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AfIsoEqZeroIffStatement.lean#L8-L9

import Mathlib
import Definitions.hex_82.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AfIsoEqZeroIff
import Mathlib
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_61.hex_65.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AfIsoEqZeroIffStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.DIV
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.afIso_ringEquiv_eq_zero_iff : ∀ (F E F' E' : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [Field F'] [NumberField F'] [Field E'] [NumberField E'] [Algebra F' E'] (s : E ≃+* E') (φ : AfE F E ≃+* AfE F' E'), (∀ x : E, φ (x ⊗ₜ[F] 1) = s x ⊗ₜ[F'] 1) → (∀ y, φ y ∈ RInt F' E' ↔ y ∈ RInt F E) → ∀ y ∈ RInt F E, ∀ P : HeightOneSpectrum (𝓞 E), (GlobalTheory.Mem.Col2.afIso F' E' (φ y) (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv s) P) = 0 ↔ GlobalTheory.Mem.Col2.afIso F E y P = 0) := by sorry
