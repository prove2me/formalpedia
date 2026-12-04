-- Prove2me | Theorems.hex_a3.hex_d9.Thm_GlobalTheory_EtC_OneCoh_dies_on_etale_with_point
-- name    : GlobalTheory.EtC.OneCoh.dies_on_etale_with_point
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:10:04.301275+00:00
-- url     : https://prove2.me/theorems/a3d94056-593d-54e9-a8f9-58e10118e227
-- title:
--   One Coh: dies on etale with point
-- statement:
--   The One Coh construction uses the dies on etale with point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorIntegerRingAlmostAllPlaces.lean#L11-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorIntegerRingAlmostAllPlaces.lean#L11-L33

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_7b.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrictlyHenselianLocalRingAcyclicEverySheaf
import Definitions.hex_64.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStrictHenselizationAtMaximalStatement
import Definitions.hex_c4.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishesOnEtaleNeighbourhood
import Definitions.hex_e8.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorIntegerRingAlmostAllPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.OneCoh

theorem GlobalTheory.EtC.OneCoh.dies_on_etale_with_point (q : ℕ) [NeZero q] (B : Type) [CommRing B] (hq : IsUnit (q : B))
    (P : Ideal B) [P.IsMaximal] (hsep : IsSepClosed (IsLocalRing.ResidueField (Localization.AtPrime P)))
    (m i : ℤ) (hm : 0 < m) (y : Ht q (sp B) m i) :
    ∃ (D : Type) (_ : CommRing D) (_ : Algebra B D) (_ : Algebra.Etale B D) (Q : Ideal D),
      Q.IsPrime ∧ Q.comap (algebraMap B D) = P ∧ (∀ d : D, ∃ b : B, d - algebraMap B D b ∈ Q) ∧
      pull _ (spMap (algebraMap B D)) _ _ y = 0 := by sorry
