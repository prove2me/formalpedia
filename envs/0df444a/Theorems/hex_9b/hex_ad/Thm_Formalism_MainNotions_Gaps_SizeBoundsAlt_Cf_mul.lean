-- Prove2me | Theorems.hex_9b.hex_ad.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_Cf_mul
-- name    : Formalism.MainNotions.Gaps.SizeBoundsAlt.Cf_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:59:14.978832+00:00
-- url     : https://prove2.me/theorems/9badae2d-d6f3-55a7-993b-89a8bef9d058
-- title:
--   Size Bounds Alt: Cf mul
-- statement:
--   The Size Bounds Alt construction uses the Cf mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LogSupSumLeOfNonvanishingDetLimit.lean#L1705-L1723
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LogSupSumLeOfNonvanishingDetLimit.lean#L1705-L1723

import Mathlib
import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_b5.hex_8b.Def_Formalism_FilteredPoleLength_LocalDescentLevels_InvFromBlocksApplyZero
import Definitions.hex_b9.hex_08.Def_Formalism_PeriodIntegrals_Transference
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_1f.hex_5c.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxBase
import Definitions.hex_51.hex_a1.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxDet
import Definitions.hex_cc.hex_69.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PairedCharacterCondition
import Definitions.hex_be.hex_9d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LogSupSumLeOfNonvanishingDetLimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.SizeBoundsAlt
variable {R : Type} [CommRing R] {ι : Type} {W : Type} {G : W → Type} [∀ w, AddCommGroup (G w)]
  (inc : ∀ w, G w →+ R) (Pr : ∀ w, G w → Prop)
variable {inc Pr}

theorem Formalism.MainNotions.Gaps.SizeBoundsAlt.Cf_mul (p0 : ∀ w, Pr w 0) (padd : ∀ w x y, Pr w x → Pr w y → Pr w (x + y)) {add : W → W → W}
    (pmul : ∀ w w' (F : G w) (F' : G w'), Pr w F → Pr w' F' →
      ∃ H : G (add w w'), inc _ H = inc w F * inc w' F' ∧ Pr _ H)
    {w w' : W} {p q : MvPolynomial ι R} (hp : Cf inc Pr w p) (hq : Cf inc Pr w' q) :
    Cf inc Pr (add w w') (p * q) := by sorry
