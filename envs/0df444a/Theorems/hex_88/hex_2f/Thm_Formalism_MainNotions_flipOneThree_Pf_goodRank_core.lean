-- Prove2me | Theorems.hex_88.hex_2f.Thm_Formalism_MainNotions_flipOneThree_Pf_goodRank_core
-- name    : Formalism.MainNotions.flipOneThree.Pf.goodRank_core
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:01:03.314875+00:00
-- url     : https://prove2.me/theorems/882f414d-1ddd-5095-a503-e7c1c73d67c0
-- title:
--   Pf: good Rank core
-- statement:
--   The Pf construction uses the good Rank core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/IsUnitDetOfOneAdd.lean#L73-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/IsUnitDetOfOneAdd.lean#L73-L119

import Definitions.hex_9b.hex_2b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LatticeCountPrimeMonoLevel
import Definitions.hex_a4.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_IsUnitDetOfOneAdd
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree

theorem Formalism.MainNotions.flipOneThree.Pf.goodRank_core {O Kf X : Type*} [CommRing O] [Field Kf] [Algebra O Kf] [AddCommGroup X] [Module O X]
    (π : O) (A : Submodule O X) {M : ℕ} (φ : Fin M → X → Kf) (D : ℕ)
    (hadd : ∀ i G G', φ i (G + G') = φ i G + φ i G') (hsmul : ∀ i (c : O) G, φ i (c • G) = algebraMap O Kf c * φ i G)
    (Y : Fin M → X) (hY : ∀ l, Y l ∈ A) (P : Matrix (Fin M) (Fin M) O) (zc zc' : Fin M → O)
    (hz : ∀ l, zc' l * zc l = π ^ D) (hφ : ∀ i l, φ i (Y l) = algebraMap O Kf (P i l * zc l))
    (hP : IsUnit P.det) : GoodRankK π A φ M D := by sorry
