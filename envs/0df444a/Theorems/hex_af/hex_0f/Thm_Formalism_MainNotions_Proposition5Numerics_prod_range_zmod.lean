-- Prove2me | Theorems.hex_af.hex_0f.Thm_Formalism_MainNotions_Proposition5Numerics_prod_range_zmod
-- name    : Formalism.MainNotions.Proposition5Numerics.prod_range_zmod
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-11T05:45:39.497487+00:00
-- url     : https://prove2.me/theorems/af0fa5c3-1210-5321-ac59-9b8645576f96
-- title:
--   Proposition5 Numerics: prod range zmod
-- statement:
--   The Proposition5 Numerics construction uses the prod range zmod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/SumMulSumProd.lean#L127-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/SumMulSumProd.lean#L127-L141

import Definitions.hex_c3.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_RestValBdG
import Definitions.hex_6b.hex_6e.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_SumMulSumProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords

theorem Formalism.MainNotions.Proposition5Numerics.prod_range_zmod {M : Type} [CommMonoid M] {J : ℕ} [NeZero J] (g : ℤ → M) :
    ∏ t ∈ Finset.range J, g (t : ℤ) = ∏ j : ZMod J, g (segZ j) := by sorry
