-- Prove2me | Theorems.hex_4b.hex_5e.Thm_Formalism_MainNotions_Proposition5Numerics_sum_mul_sum_prod
-- name    : Formalism.MainNotions.Proposition5Numerics.sum_mul_sum_prod
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-11T05:45:54.96655+00:00
-- url     : https://prove2.me/theorems/4b5e6728-f596-57d9-90a2-dbec6d58fa3b
-- title:
--   Proposition5 Numerics: sum mul sum prod
-- statement:
--   The Proposition5 Numerics construction uses the sum mul sum prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/SumMulSumProd.lean#L143-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/SumMulSumProd.lean#L143-L149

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

theorem Formalism.MainNotions.Proposition5Numerics.sum_mul_sum_prod {M : Type} [CommRing M] {G : Type} [Fintype G] {N1 N2 : ℕ} (a : Fin N1 → G → M)
    (b : Fin N2 → G → M) :
    (∑ i, ∏ j, a i j) * (∑ i, ∏ j, b i j) =
      ∑ q : Fin (N1 * N2), ∏ j, (a (finProdFinEquiv.symm q).1 j * b (finProdFinEquiv.symm q).2 j) := by sorry
