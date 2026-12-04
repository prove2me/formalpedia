-- Prove2me | Theorems.hex_57.hex_3d.Thm_LateralTheory_EtaleFoundations_stD_lof
-- name    : LateralTheory.EtaleFoundations.stD_lof
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T16:38:18.218935+00:00
-- url     : https://prove2.me/theorems/573d293f-67ee-5845-8e07-573d07a4f776
-- title:
--   Etale Foundations: st D lof
-- statement:
--   The Etale Foundations construction uses the st D lof property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorCycleLocallyLowersTopDegreeOfRowExact.lean#L22-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorCycleLocallyLowersTopDegreeOfRowExact.lean#L22-L31

import Definitions.hex_85.hex_d2.Def_Development_EtaleCohomology_TateTwists_EtaleTensorCyclesLocallyLiftOfRowExactAndDescent
import Definitions.hex_a6.hex_49.Def_Development_EtaleCohomology_TateTwists_EtaleTensorCycleLocallyLowersTopDegreeOfRowExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open scoped TensorProduct DirectSum
open LateralTheory LateralTheory.EtaleFoundations

theorem LateralTheory.EtaleFoundations.stD_lof {R : Type} [CommRing R] (C J : Cx R) (U : Scheme.{0}) (w w' : ℤ) (h : w + 1 = w') (a b : ℤ) (hab : a + b = w)
    (v : Sec (C.X a) U ⊗[ULift.{1} R] Sec (J.X b) U) :
    stD C J U w w' h (DirectSum.lof (ULift.{1} R) (({p : ℤ × ℤ // p.1 + p.2 = w})) ((fun q : {p : ℤ × ℤ // p.1 + p.2 = w} => Sec (HomologicalComplex.X C q.1.1) U ⊗[ULift.{1} _] Sec (HomologicalComplex.X J q.1.2) U)) ⟨(a, b), hab⟩ v) =
      DirectSum.lof (ULift.{1} R) (({p : ℤ × ℤ // p.1 + p.2 = w'})) ((fun q : {p : ℤ × ℤ // p.1 + p.2 = w'} => Sec (HomologicalComplex.X C q.1.1) U ⊗[ULift.{1} _] Sec (HomologicalComplex.X J q.1.2) U)) ⟨(a + 1, b), by omega⟩
          (TensorProduct.map ((C.d a (a + 1)).hom.app (op U)).hom LinearMap.id v) +
        (a.negOnePow : ℤ) • DirectSum.lof (ULift.{1} R) (({p : ℤ × ℤ // p.1 + p.2 = w'})) ((fun q : {p : ℤ × ℤ // p.1 + p.2 = w'} => Sec (HomologicalComplex.X C q.1.1) U ⊗[ULift.{1} _] Sec (HomologicalComplex.X J q.1.2) U)) ⟨(a, b + 1), by omega⟩
          (TensorProduct.map LinearMap.id ((J.d b (b + 1)).hom.app (op U)).hom v) := by sorry
