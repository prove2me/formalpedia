-- Prove2me | Theorems.hex_d9.hex_9d.Thm_Formalism_L2_Indef_Tree_DepthCond_leafDepthRam_of
-- name    : Formalism.L2.Indef.Tree.DepthCond.leafDepthRam_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T18:19:34.351647+00:00
-- url     : https://prove2.me/theorems/d99d0d02-4831-58fe-a2e4-cd2b38d158b1
-- title:
--   Depth Cond: leaf Depth Ram of
-- statement:
--   The Depth Cond construction uses the leaf Depth Ram of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/DepthCond.lean#L198-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/DepthCond.lean#L198-L266

import Mathlib
import Definitions.hex_d6.hex_db.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ExampleSatisfiesConditionsAtFive
import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_d4.hex_eb.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthCond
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
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.DIV Formalism.BasicNotions
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {Bs : DefBase K} {Df : DefSide Bs} {S : IndefData Df} {P : Type} [Group P] [Finite P] {c : OnConst}

theorem Formalism.L2.Indef.Tree.DepthCond.leafDepthRam_of (N : IndefNum Bs) (O : OnObj S P c) (Nd : NumDatum) (ι : Bs.J → ℕ)
    (e₁ e₂ : HeightOneSpectrum (𝓞 K) → ℕ) (ν νW sW s1 : HeightOneSpectrum (𝓞 K) → Bs.J → ℝ) (DL Dk : Bs.J → ℝ) (C₀ : ℝ)
    (cR : RoundCore) (cM : RamCore) (cF : FjPCore) (cD : FRamDCore)
    (hPg : LeafPage O) (hSz : LeafSizes O) (tE : TieE O e₁ e₂ ν) (tF : ContentEqualsDatumContent N Nd ι)
    (tP : TiePrimes O Nd) (tK : TieFK O Nd)
    (tS : TieScale S ν νW sW) (tσ : TieSigma O sW s1) (iν : CrudeRam O νW DL) (iS : SprimeRam O s1) (iD : DegScale O DL Dk) (iW : DegWeight O Dk C₀) (iP : PageRam O C₀) (iB : WtRam O Nd ι) :
    LeafDepthRam N O := by sorry
