-- Prove2me | Theorems.hex_d0.hex_3b.Thm_Formalism_MainNotions_flipOneThree_Pf_scale_neg_mono
-- name    : Formalism.MainNotions.flipOneThree.Pf.scale_neg_mono
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:03:55.617897+00:00
-- url     : https://prove2.me/theorems/d03b0a7e-24bb-5136-a8b6-2ebd7ec90b5d
-- title:
--   Pf: scale neg mono
-- statement:
--   The Pf construction uses the scale neg mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/LatticeCountPrimeMonoLevel.lean#L29-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/LatticeCountPrimeMonoLevel.lean#L29-L42

import Definitions.hex_e4.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoLowerBoundLargeConductor
import Definitions.hex_9b.hex_2b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LatticeCountPrimeMonoLevel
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

theorem Formalism.MainNotions.flipOneThree.Pf.scale_neg_mono {O Kf X : Type*} [CommRing O] [Field Kf] [Algebra O Kf] [AddCommGroup X] [Module Kf X]
    [Module O X] [IsScalarTower O Kf X] (w : O) (hw : algebraMap O Kf w ≠ 0) {t t' : ℕ} (h : t ≤ t')
    (M : Submodule O X) :
    scale (algebraMap O Kf w ^ (-(t : ℤ))) M ≤ scale (algebraMap O Kf w ^ (-(t' : ℤ))) M := by sorry
