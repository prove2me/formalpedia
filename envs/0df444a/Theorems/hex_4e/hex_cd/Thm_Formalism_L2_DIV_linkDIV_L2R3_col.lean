-- Prove2me | Theorems.hex_4e.hex_cd.Thm_Formalism_L2_DIV_linkDIV_L2R3_col
-- name    : Formalism.L2.DIV.linkDIV_L2R3_col
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T13:49:33.857787+00:00
-- url     : https://prove2.me/theorems/4ecd1503-a44b-58f1-8f28-d4ffb4b1404d
-- title:
--   DIV: link DIV L2 R3 col
-- statement:
--   The DIV construction uses the link DIV L2 R3 col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/LinkDIVL2R3Col.lean#L54-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/LinkDIVL2R3Col.lean#L54-L68

import Mathlib
import Definitions.hex_b4.hex_fa.Def_Formalism_LocalToGlobal_Divisibility_ConstantGeTwentyEight
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Definitions.hex_36.hex_2a.Def_Formalism_LocalToGlobal_IndefiniteReal_FaceOf3
import Definitions.hex_9c.hex_33.Def_Formalism_LocalToGlobal_Divisibility_LinkDIVL2R3Col
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.Indef
variable {X : Col.Fields} {Pr : Col.Primes X} {R : Ranks} (W : Col.Wts X Pr.Word R) (Ch : Col.Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (hX : X.Ok)
  (v0 : InfinitePlace X.K) (TU : Finset (Tup X.F X.E X.K S))
  (Xg : Finset (Col.G0 X.E Pr.vGs R.r → X.K)) (S0 : Set (HeightOneSpectrum (𝓞 X.E)))
  (xiVal : Tup X.F X.E X.K S → HeightOneSpectrum (𝓞 X.E) → X.Kˣ)
  (trIv : Fin R.m → (Col.LevOffI ∅ Pr.vGs S0 × List ℕ → X.K) → Col.LevOffI ∅ Pr.vGs S0 × List ℕ → X.K)

theorem Formalism.L2.DIV.linkDIV_L2R3_col (hH : ColHyp3 W Ch sel v0 TU Xg S0) (hI : (colFam3 W Ch sel hX v0 TU Xg S0 xiVal trIv).TrISep)
    (P0 P1 : Col.LevFam X.E X.K R.r Pr.vGs)
    (Dc : ∀ Zs : DefSub (colFam3 W Ch sel hX v0 TU Xg S0 xiVal trIv).amb3,
      DefCols ((colIn3 W Ch sel hX v0 TU Xg S0 xiVal trIv).side3 P1.grp P1.chr Zs))
    (Sp : ∀ Zs : DefSub (colFam3 W Ch sel hX v0 TU Xg S0 xiVal trIv).amb3, SPer (Dc Zs))
    (Zsc : DefSub (colFam3 W Ch sel hX v0 TU Xg S0 xiVal trIv).amb3 → IndefScale (colFam3 W Ch sel hX v0 TU Xg S0 xiVal trIv).base3)
    (cf : ConvFace (colFam3 W Ch sel hX v0 TU Xg S0 xiVal trIv).base3) (C CH : ℝ)
    (Pk : IndefPkgR (colFam3 W Ch sel hX v0 TU Xg S0 xiVal trIv).amb3
      (Formalism.IndefR.Cx.faceOf3 (colIn3 W Ch sel hX v0 TU Xg S0 xiVal trIv) P0.grp P0.chr P1.grp P1.chr Dc Sp Zsc) cf C CH)
    {Pl : Type} [Fintype Pl] [DecidableEq Pl] (Rn : RecNums (colFam3 W Ch sel hX v0 TU Xg S0 xiVal trIv).base3.J Pl)
    (u : (Dc Pk.Zs).Mem) (Nu : Submodule (𝓞 X.K) (Fin ((Dc Pk.Zs).a u) → X.K)) (sg : HeightOneSpectrum (𝓞 X.K) → ℝ)
    (I : DivInputsR Pk.core Rn u Nu sg) : DivClausesR Pk.core Rn u Nu sg := by sorry
