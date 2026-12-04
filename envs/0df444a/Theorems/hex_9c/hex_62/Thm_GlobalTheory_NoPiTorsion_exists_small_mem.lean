-- Prove2me | Theorems.hex_9c.hex_62.Thm_GlobalTheory_NoPiTorsion_exists_small_mem
-- name    : GlobalTheory.NoPiTorsion.exists_small_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:43:45.063479+00:00
-- url     : https://prove2.me/theorems/9c62cadc-90eb-56ce-aec1-6c507bfbcefc
-- title:
--   No Pi Torsion: exists small mem
-- statement:
--   The No Pi Torsion construction uses the exists small mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinitePointsAbelianVarietyOfNoPiTorsion.lean#L13-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinitePointsAbelianVarietyOfNoPiTorsion.lean#L13-L33

import Mathlib
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_ab.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FinitePointsOfIsOpenImmersion
import Definitions.hex_ca.hex_b5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Spread
import Definitions.hex_dd.hex_de.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FinitePointsAbelianVarietyOfNoTorsion
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AbelianVarietyTorsionCardEqPowProof
import Definitions.hex_f9.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardKerIntegralCombinationEndoLePowStatement
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePointsAbelianVarietyOfNoPiTorsion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory CategoryTheory.Hom.group
open GlobalTheory GlobalTheory.NoPiTorsion

theorem GlobalTheory.NoPiTorsion.exists_small_mem {R : Type} [CommRing R] (I : Ideal R) [Finite (R ⧸ I)] {d : ℕ} (a : Fin d → R)
    (ha : LinearIndependent ℤ a) (K : ℕ) (hK : Nat.card (R ⧸ I) < (K + 1) ^ d) :
    ∃ n : Fin d → ℤ, (∀ i, (n i).natAbs ≤ K) ∧ ∑ i, n i • a i ≠ 0 ∧ ∑ i, n i • a i ∈ I := by sorry
