-- Prove2me | Theorems.hex_96.hex_ef.Thm_GlobalTheory_EtC_LeraySurj_reduce
-- name    : GlobalTheory.EtC.LeraySurj.reduce
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T10:40:16.338161+00:00
-- url     : https://prove2.me/theorems/96ef8dee-c629-5066-ab97-39b929dde0bd
-- title:
--   Leray Surj: reduce
-- statement:
--   The Leray Surj construction uses the reduce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSimplicialCochainRepresentingClassAcyclicL.lean#L73-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSimplicialCochainRepresentingClassAcyclicL.lean#L73-L91

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_56.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSpaceCohomologyPresheafClassesAsCocyclesStatement
import Definitions.hex_0d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafBasicPropertiStatement
import Definitions.hex_63.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSimplicialCochainRepresentingClassAcyclicL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.LeraySurj
variable {R : Type} [CommRing R]

theorem GlobalTheory.EtC.LeraySurj.reduce (F : Shv R) (E : Spc) (n : ℕ)
    (hyp : ∀ k m : ℕ, 0 < m → k + m = n → ∀ y : H R (disc.obj (E.obj (op ⦋k⦌))) F m, y = 0)
    (x : H R E F n) (j : ℕ) (hj : j ≤ n) :
    ∃ z : Cocycle ((chains R).obj E) (res R F) n, CohomologyClass.mk z = x ∧
      ∀ (p q : ℤ) (hpq : p + n = q), -(j : ℤ) < p → z.1.v p q hpq = 0 := by sorry
