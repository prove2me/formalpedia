-- Prove2me | Theorems.hex_63.hex_4d.Thm_GlobalTheory_GLq_Opp_vanish
-- name    : GlobalTheory.GLq.Opp.vanish
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T08:57:35.985002+00:00
-- url     : https://prove2.me/theorems/634db1db-49ae-5beb-8276-814ad3fc9232
-- title:
--   Opp: vanish
-- statement:
--   The Opp construction uses the vanish property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntertwinerUnipotentInvariant.lean#L421-L491
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntertwinerUnipotentInvariant.lean#L421-L491

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharLab
import Definitions.hex_e5.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentOfIrrCharacterOrthogonalCentralStatement
import Definitions.hex_08.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GroupAlgebraTraceIdempotentAndIrreducibleDegreeStatement
import Definitions.hex_e2.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraFrobeniusReciprocityStatement
import Definitions.hex_3c.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelExistsUniqueGLnStatement
import Definitions.hex_a2.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesCentralIdempotentLawsStatement
import Definitions.hex_78.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelMulOfConstituentStatement
import Definitions.hex_81.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntertwinerUnipotentInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.GLq GlobalTheory.GLp Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.Opp
variable {g : ℕ} [Fact g.Prime] {k l n : ℕ}

theorem GlobalTheory.GLq.Opp.vanish (L : LabelDatum g) (h5 : 5 ≤ g) (hG : Green) {W W' : Type}
    [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W'] (T : W →ₗ[ℂ] W') (n : ℕ) :
    ∀ (ρ : Representation ℂ (Gn g n) W) (ρ' : Representation ℂ (Gn g n) W') (a : Fin n → ℤ),
    (∀ u : Gn g n, (∀ i j, ¬ a i < a j → (u : Mt g n) i j = (1 : Mt g n) i j) → T ∘ₗ ρ u = T) →
    (∀ u : Gn g n, (∀ i j, ¬ a j < a i → (u : Mt g n) i j = (1 : Mt g n) i j) → ρ' u ∘ₗ T = T) →
    (∀ m : Gn g n, (∀ i j, a i ≠ a j → (m : Mt g n) i j = 0) → T ∘ₗ ρ m = ρ' m ∘ₗ T) →
    ∀ f f' : (ZMod g)[X], f ≠ f' → ∀ w, ρ'.asAlgebraHom (eSerC L n f') (T (ρ.asAlgebraHom (eSerC L n f) w)) = 0 := by sorry
