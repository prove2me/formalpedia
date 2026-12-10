-- Prove2me | Theorems.hex_99.hex_81.Thm_Formalism_L2_DIV_Arith4S_arithClause_rec
-- name    : Formalism.L2.DIV.Arith4S.arithClause_rec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T20:43:09.714954+00:00
-- url     : https://prove2.me/theorems/9981b7a5-697e-5b9d-bf96-1545ef6b8113
-- title:
--   Arith4 S: arith Clause rec
-- statement:
--   The Arith4 S construction uses the arith Clause rec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/ArithClauseRec.lean#L22-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/ArithClauseRec.lean#L22-L62

import Mathlib
import Definitions.hex_29.hex_d8.Def_Formalism_LocalToGlobal_Divisibility_EigenvalueSumLeClosedOf
import Definitions.hex_8a.hex_98.Def_Formalism_LocalToGlobal_Divisibility_ArithClauseRec
import Theorems.hex_2c.hex_d8.Thm_Formalism_L2_Col_SameAt_refl
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_6a.hex_e5.Thm_Formalism_MainNotions_PlaneGram_TwistData_ChOK_dg
import Theorems.hex_34.hex_d5.Thm_Formalism_MainNotions_PlaneGram_TwistData_SameBlockAlt_refl
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.Arith4S
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
open NumberField IsDedekindDomain
variable {D : D7} (L : SizeData₂ D) (Del h0 : ℕ)

theorem Formalism.L2.DIV.Arith4S.arithClause_rec (hS : SizesAt L) (hDel : D.s.Del = (Del : ℚ)) (hh0 : L.etaSz = (D.R.m : ℝ) * (h0 : ℝ))
    (P5 : ParameterChoice' D L) (hFD : L.FDef) (hK : DV.KapDef D)
    {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} (A3 : FamIn3 D.what₂.LL G Pl0 I0 Ty T D.R.m)
    (hc : Fintype.card G = D.what₂.restRowsFiniteGroupCard) (P0 : Subgroup G) (ψ0 : P0 →* D.what₂.LLˣ) (P1 : Subgroup G)
    (ψ1 : P1 →* D.what₂.LLˣ) (Dc : ∀ Zs : DefSub A3.fam3.amb3, DefCols (A3.side3 P1 ψ1 Zs))
    (Sp : ∀ Zs : DefSub A3.fam3.amb3, SPer (Dc Zs)) (cf : ConvFace A3.fam3.base3) (C CH Ch Ce cD : ℝ)
    (hTf : Finite T) (hDG : DGamSize A3.A P0 ψ0 (ofRecord D L Del h0) L.Nc hTf 1 cD)
    (hC : 0 ≤ C) (hCh : 0 ≤ Ch)
    (hx : x0F L.sc.eps L.Ct L.Cc CH (ceF C Ce cD (c0F Ch L.Cc P5.CYL L.Ct)) ≤ L.sc.x) :
    ∀ Pk : IndefPkgR A3.fam3.amb3
        (Formalism.IndefR.Cx.faceOf3 A3 P0 ψ0 P1 ψ1 Dc Sp (ZscFix3 A3 P0 ψ0 (ofRecord D L Del h0) (Equiv.refl _) L.Nc Ch)) cf C CH,
    ∃ (lam0 Sw C1 : ℝ) (H : ∀ u, (ofRecord D L Del h0).NumFacts (letterOf D L Del h0 u) L.Nc lam0
        (c0F Ch L.Cc P5.CYL L.Ct) (ceF C Ce cD (c0F Ch L.Cc P5.CYL L.Ct)) Ch Sw C1) (dg : ℕ),
      0 < dg ∧ (∀ j t, (A3.A.fam.L j t).DG (A3.A.fam.lvlA P0 ψ0) ∣ dg) ∧
      ∀ u, ArithAt A3 1 P0 ψ0 P1 ψ1 Dc Sp (ZscFix3 A3 P0 ψ0 (ofRecord D L Del h0) (Equiv.refl _) L.Nc Ch) cf C CH Pk
        (RecNums.ofNum (ofRecord D L Del h0) (Equiv.refl _) (letterOf D L Del h0 u) ((D.mem u).A.T) L.Nc lam0
          (c0F Ch L.Cc P5.CYL L.Ct) (ceF C Ce cD (c0F Ch L.Cc P5.CYL L.Ct)) Ch Sw C1 (H u))
        (fun _ => divSize L Ce) dg := by sorry
