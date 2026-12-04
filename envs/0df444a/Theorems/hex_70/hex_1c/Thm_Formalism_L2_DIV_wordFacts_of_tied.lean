-- Prove2me | Theorems.hex_70.hex_1c.Thm_Formalism_L2_DIV_wordFacts_of_tied
-- name    : Formalism.L2.DIV.wordFacts_of_tied
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T14:07:00.414352+00:00
-- url     : https://prove2.me/theorems/701cb5b2-21d7-5026-b0a4-1b0454d5163e
-- title:
--   DIV: word Facts of tied
-- statement:
--   The DIV construction uses the word Facts of tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/RecBridge.lean#L227-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/RecBridge.lean#L227-L242

import Mathlib
import Definitions.hex_b4.hex_fa.Def_Formalism_LocalToGlobal_Divisibility_ConstantGeTwentyEight
import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_1f.hex_55.Def_Formalism_LocalToGlobal_Divisibility_NumbersLink
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_a1.hex_21.Def_Formalism_SharpRestriction_AdmissibleParameterJoins
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_61.hex_72.Def_Formalism_SharpRestriction_Divisibility_ClosedSizeLink_DivisionAdmissibleFamilyOfData
import Definitions.hex_e5.hex_36.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_ValIntNonneg
import Definitions.hex_e8.hex_4d.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_ShiftIdealSgFl
import Definitions.hex_fb.hex_f6.Def_Formalism_LocalToGlobal_GroupLattices_ServJointF
import Definitions.hex_9c.hex_33.Def_Formalism_LocalToGlobal_Divisibility_LinkDIVL2R3Col
import Definitions.hex_15.hex_65.Def_Formalism_SharpRestriction_Divisibility_HookProducts_RBTieOp
import Definitions.hex_15.hex_2c.Def_Formalism_SharpRestriction_Divisibility_HookProducts_RBTieMu
import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
open Formalism.BasicNotions
variable {D : D7} {Bs : DefBase D.what₂.LL} {Df0 Df1 : DefSide Bs} {Dc : DefCols Df1} {Sp : SPer Dc} {Nn : IndefNum Bs}

theorem Formalism.L2.DIV.wordFacts_of_tied {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ} {A : FamIn D.what₂.LL G Pl0 T m}
    {P0 : Subgroup G} {ψ0 : P0 →* D.what₂.LLˣ} {Ps : Subgroup G} {ψs : Ps →* D.what₂.LLˣ} {Zs : DefSub A.fam.amb}
    {Df0' : DefSide A.fam.base} {Dc' : DefCols (A.side Ps ψs Zs)} {Sp' : SPer Dc'} {Nn' : IndefNum A.fam.base}
    (L : SizeData₂ D) (C Cabs : ℝ) (u : D.what₂.Word)
    (P : IndefCoreR Df0' (A.side Ps ψs Zs) Dc' Sp' Nn') {S0 : IndefData (A.side P0 ψ0 Zs)} {X0 : BaseLevelRowSide D}
    {NuC : ∀ w, Submodule (𝓞 D.what₂.LL) (Fin (Dc'.a w) → D.what₂.LL)}
    {I : DivisionCompatibilityData D A P0 ψ0 Ps ψs Zs S0 P.cols.toIndefData X0 Dc'}
    (hT : DivisionCompatible D A P0 ψ0 Ps ψs Zs S0 P.cols.toIndefData X0 P.cols.col NuC I)
    {Pl : Type} [Fintype Pl] [DecidableEq Pl] (R : RecNums A.fam.base.J Pl)
    (Nu : Submodule (𝓞 D.what₂.LL) (Fin (Dc'.a (I.wU u)) → D.what₂.LL)) (sg : HeightOneSpectrum (𝓞 D.what₂.LL) → ℝ)
    (hcl : DivClausesR P R (I.wU u) Nu sg) (hNs : NuC (I.wU u) = shiftLat Nu sg)
    (tH : R.hu - meanLog P.cols.κ = D.div.h u) (tFo : 2 * FoOfR P = L.Fo)
    (tR : R.rhs ≤ L.MAIN u + C * (D.host.TT.card : ℝ) * L.sc.a * L.La +
      C * (D.R.m : ℝ) * (L.B0 + L.Nc) * L.sc.x ^ (Cabs * L.sc.eps)) :
    WordFacts L C Cabs u := by sorry
