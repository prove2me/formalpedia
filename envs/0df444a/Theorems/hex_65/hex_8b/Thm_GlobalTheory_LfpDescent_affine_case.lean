-- Prove2me | Theorems.hex_65.hex_8b.Thm_GlobalTheory_LfpDescent_affine_case
-- name    : GlobalTheory.LfpDescent.affine_case
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:15:14.880289+00:00
-- url     : https://prove2.me/theorems/658bc75f-9d19-58d3-8b3a-f550fa05cc75
-- title:
--   Lfp Descent: affine case
-- statement:
--   The Lfp Descent construction uses the affine case property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallyFinitePresentationOfEtaleCover.lean#L88-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallyFinitePresentationOfEtaleCover.lean#L88-L99

import Mathlib
import Definitions.hex_c2.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinitePartLePreimageOfClosedFibreSubset
import Definitions.hex_a9.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyFinitePresentationOfEtaleCover
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open GlobalTheory GlobalTheory.LfpDescent

theorem GlobalTheory.LfpDescent.affine_case {X Y Z : Scheme.{0}} [IsAffine X] [IsAffine Y] [IsAffine Z] (h : X ⟶ Y)
    (f : Y ⟶ Z) [Flat h] [Surjective h] [IsFinite f] [IsFinite (h ≫ f)]
    [LocallyOfFinitePresentation (h ≫ f)] : LocallyOfFinitePresentation f := by sorry
