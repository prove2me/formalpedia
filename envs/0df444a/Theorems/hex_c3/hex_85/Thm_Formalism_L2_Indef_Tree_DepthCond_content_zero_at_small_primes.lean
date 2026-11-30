-- Prove2me | Theorems.hex_c3.hex_85.Thm_Formalism_L2_Indef_Tree_DepthCond_content_zero_at_small_primes
-- name    : Formalism.L2.Indef.Tree.DepthCond.content_zero_at_small_primes
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:26:35.491405+00:00
-- url     : https://prove2.me/theorems/c385ac2a-fb89-41b7-b2aa-f031d15b319f
-- title:
--   Depth Cond: content zero at small primes
-- statement:
--   The Depth Cond construction uses the content zero at small primes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/ContentZeroAtSmallPrimes.lean#L13-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/ContentZeroAtSmallPrimes.lean#L13-L24

import Mathlib
import Definitions.hex_f1.hex_70.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthCondPf
import Definitions.hex_e8.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ContentZeroAtSmallPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.Indef.Tree.DepthCond
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {Bs : DefBase K} {Df : DefSide Bs} {S : IndefData Df} {P : Type} [Group P] [Finite P] {c : OnConst}

theorem Formalism.L2.Indef.Tree.DepthCond.content_zero_at_small_primes (N : IndefNum Bs) (O : OnObj S P c) (Nd : NumDatum) (ι : Bs.J → ℕ)
    (hPg : LeafPage O) (tF : ContentEqualsDatumContent N Nd ι) (tP : TiePrimes O Nd) :
    ∀ w : HeightOneSpectrum (𝓞 K), plc w ∈ O.sm → ∀ j, N.F0 w j = 0 := by sorry
