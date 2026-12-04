-- Prove2me | Theorems.hex_cd.hex_cf.Thm_LateralTheory_EtaleFoundations_lift_lof
-- name    : LateralTheory.EtaleFoundations.lift_lof
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T16:38:16.902829+00:00
-- url     : https://prove2.me/theorems/cdcfe571-f8f1-596a-848e-8fe471d43003
-- title:
--   Etale Foundations: lift lof
-- statement:
--   The Etale Foundations construction uses the lift lof property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorCycleLocallyLowersTopDegreeOfRowExact.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorCycleLocallyLowersTopDegreeOfRowExact.lean#L33-L37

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

theorem LateralTheory.EtaleFoundations.lift_lof {R : Type} [CommRing R] {C J T : Cx R} (τ : Pair C J T) (U : Scheme.{0}) (w : ℤ) (p : ({p : ℤ × ℤ // p.1 + p.2 = w}))
    (v : Sec (C.X p.1.1) U ⊗[ULift.{1} R] Sec (J.X p.1.2) U) : τ.lift U w (DirectSum.lof (ULift.{1} R) (({p : ℤ × ℤ // p.1 + p.2 = w})) ((fun q : {p : ℤ × ℤ // p.1 + p.2 = w} => Sec (HomologicalComplex.X C q.1.1) U ⊗[ULift.{1} _] Sec (HomologicalComplex.X J q.1.2) U)) p v) =
      TensorProduct.lift (τ.mul U p.1.1 p.1.2 w p.2) v := by sorry
