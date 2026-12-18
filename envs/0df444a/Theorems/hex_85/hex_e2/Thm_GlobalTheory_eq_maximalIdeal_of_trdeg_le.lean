-- Prove2me | Theorems.hex_85.hex_e2.Thm_GlobalTheory_eq_maximalIdeal_of_trdeg_le
-- name    : GlobalTheory.eq_maximalIdeal_of_trdeg_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-17T23:55:01.270244+00:00
-- url     : https://prove2.me/theorems/85e289ed-d43d-5ae3-84d4-d6095c903534
-- title:
--   Global Theory: eq maximal Ideal of trdeg le
-- statement:
--   The Global Theory construction uses the eq maximal Ideal of trdeg le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqMaximalIdealOfTrdegLe.lean#L7-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqMaximalIdealOfTrdegLe.lean#L7-L81

import Mathlib
import Definitions.hex_dc.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBaseAlt
import Definitions.hex_35.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqMaximalIdealOfTrdegLe
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open GlobalTheory

theorem GlobalTheory.eq_maximalIdeal_of_trdeg_le (F A : Type) [Field F] [CommRing A] [IsDomain A]
    [IsLocalRing A] [Algebra F A] (hA : Algebra.EssFiniteType F A) (p : Ideal A)
    (hp : p.IsPrime)
    (htr : Algebra.trdeg F (FractionRing (A ⧸ p)) ≤ Algebra.trdeg F (ResidueField A)) :
    p = maximalIdeal A := by sorry
