-- Prove2me | Theorems.hex_4d.hex_52.Thm_GlobalTheory_PlaceInt_LocBasis_isPrincipalIdealRing_loc
-- name    : GlobalTheory.PlaceInt.LocBasis.isPrincipalIdealRing_loc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:05:05.843134+00:00
-- url     : https://prove2.me/theorems/4d52db8e-7d3f-5207-a385-9e62780e311f
-- title:
--   Loc Basis: is Principal Ideal Ring loc
-- statement:
--   The Loc Basis construction uses the is Principal Ideal Ring loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/IsPrincipalIdealRingLoc.lean#L82-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/IsPrincipalIdealRingLoc.lean#L82-L118

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_c8.hex_85.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsPrincipalIdealRingLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PlaceInt GlobalTheory.PlaceInt.LocBasis
open NumberField Module
open scoped nonZeroDivisors

theorem GlobalTheory.PlaceInt.LocBasis.isPrincipalIdealRing_loc (E : Type) [Field E] [NumberField E] (m : ℕ) (hm : 0 < m)
    (hS : primeTo (𝓞 E) m ≤ (𝓞 E)⁰) (A : Type) [CommRing A] [IsDomain A] [Algebra (𝓞 E) A]
    [IsLocalization (primeTo (𝓞 E) m) A] : IsPrincipalIdealRing A := by sorry
