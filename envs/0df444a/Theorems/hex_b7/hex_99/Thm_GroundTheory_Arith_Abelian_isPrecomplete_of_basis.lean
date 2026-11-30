-- Prove2me | Theorems.hex_b7.hex_99.Thm_GroundTheory_Arith_Abelian_isPrecomplete_of_basis
-- name    : GroundTheory.Arith.Abelian.isPrecomplete_of_basis
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:08:26.874027+00:00
-- url     : https://prove2.me/theorems/b799465a-3652-5aa7-9460-b94454ee08d7
-- title:
--   Abelian: is Precomplete of basis
-- statement:
--   The Abelian construction uses the is Precomplete of basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/CompleteIntegralClosure.lean#L33-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/CompleteIntegralClosure.lean#L33-L50

import Mathlib
import Definitions.hex_02.hex_58.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_CompleteIntegralClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
noncomputable section
open IsLocalRing
variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Finite ι]

theorem GroundTheory.Arith.Abelian.isPrecomplete_of_basis (I : Ideal R) [IsPrecomplete I R] (b : Module.Basis ι R M) :
    IsPrecomplete I M := by sorry
