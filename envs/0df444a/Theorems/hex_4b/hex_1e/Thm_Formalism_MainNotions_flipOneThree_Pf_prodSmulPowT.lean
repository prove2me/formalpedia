-- Prove2me | Theorems.hex_4b.hex_1e.Thm_Formalism_MainNotions_flipOneThree_Pf_prodSmulPowT
-- name    : Formalism.MainNotions.flipOneThree.Pf.prodSmulPowT
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:03:46.433626+00:00
-- url     : https://prove2.me/theorems/4b1e3332-ef41-5a58-b4ee-576c449de439
-- title:
--   Pf: prod Smul Pow T
-- statement:
--   The Pf construction uses the prod Smul Pow T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/ProdSmulPowT.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/ProdSmulPowT.lean#L37-L40

import Definitions.hex_c2.hex_da.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LatticeMapsOfFunctorComparison
import Definitions.hex_0e.hex_12.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_Tensor
import Definitions.hex_32.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ProdSmulPowT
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.GradedWeylDivisibility MvPolynomial
variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {n' k n : ℕ} (TT : Finset (Fin n'))

theorem Formalism.MainNotions.flipOneThree.Pf.prodSmulPowT {σ ι : Type} [Fintype ι] (c : K) (w : ι → MvPolynomial σ K) :
    ∏ s, (c • w s) = c ^ Fintype.card ι • ∏ s, w s := by sorry
