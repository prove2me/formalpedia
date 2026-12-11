-- Prove2me | Theorems.hex_72.hex_d4.Thm_Formalism_MainNotions_Proposition5Numerics_support_homComp
-- name    : Formalism.MainNotions.Proposition5Numerics.support_homComp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-11T05:45:58.003769+00:00
-- url     : https://prove2.me/theorems/72d45f7b-d932-58f1-ad10-6387de2191a0
-- title:
--   Proposition5 Numerics: support hom Comp
-- statement:
--   The Proposition5 Numerics construction uses the support hom Comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/SumMulSumProd.lean#L99-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/SumMulSumProd.lean#L99-L105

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

theorem Formalism.MainNotions.Proposition5Numerics.support_homComp {R : Type} [CommRing R] {ι : Type} {n : ℕ} (δ : ι → ℕ) (F : MvPolynomial (ι × Fin n) R)
    (mo : ι × Fin n →₀ ℕ) (h : mo ∈ (homComp δ F).support) : mo ∈ F.support ∧ ∀ i, multideg mo i = δ i := by sorry
