-- Prove2me | Theorems.hex_ad.hex_58.Thm_GlobalTheory_LocAcycUnits_units_localization_pow_surj
-- name    : GlobalTheory.LocAcycUnits.units_localization_pow_surj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T09:22:06.68096+00:00
-- url     : https://prove2.me/theorems/ad588c6c-ce77-5183-b90f-d9915698ecdd
-- title:
--   Loc Acyc Units: units localization pow surj
-- statement:
--   The Loc Acyc Units construction uses the units localization pow surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitsLocalizationPowSurj.lean#L21-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitsLocalizationPowSurj.lean#L21-L52

import Mathlib
import Definitions.hex_6c.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitsLocalizationStrictHenselianEqConstMulUnitStatement
import Definitions.hex_20.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitPowEq
import Definitions.hex_74.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitsLocalizationPowSurj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.LocAcycUnits
open Polynomial

theorem GlobalTheory.LocAcycUnits.units_localization_pow_surj : ∀ (T O : Type) [CommRing T] [IsDomain T] [IsLocalRing T] [CommRing O] [Algebra T O] [Algebra (Polynomial T) O] [IsScalarTower T (Polynomial T) O] [HenselianLocalRing O] [IsSepClosed (ResidueField O)] (q : ℕ), (IsDomain T ∧ ∀ f : Polynomial T, f.Monic → 0 < f.natDegree → ∃ x : T, f.eval x = 0) → IsUnit (q : T) → 0 < q → (∃ (ι : Type) (_ : Preorder ι) (_ : IsDirected ι (· ≤ ·)) (_ : Nonempty ι) (Si : ι → Subalgebra (Polynomial T) O), Monotone Si ∧ (∀ s : O, ∃ i, s ∈ Si i) ∧ ∀ i, ∃ (A : Type) (_ : CommRing A) (_ : Algebra (Polynomial T) A) (_ : Algebra.Etale (Polynomial T) A) (q : Ideal A) (_ : q.IsPrime), Nonempty (Localization.AtPrime q ≃ₐ[(Polynomial T)] Si i)) → ∀ u : (Localization (Algebra.algebraMapSubmonoid O (nonZeroDivisors T)))ˣ, ∃ v : (Localization (Algebra.algebraMapSubmonoid O (nonZeroDivisors T)))ˣ, v ^ q = u := by sorry
