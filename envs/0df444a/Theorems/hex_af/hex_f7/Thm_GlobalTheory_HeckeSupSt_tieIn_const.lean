-- Prove2me | Theorems.hex_af.hex_f7.Thm_GlobalTheory_HeckeSupSt_tieIn_const
-- name    : GlobalTheory.HeckeSupSt.tieIn_const
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:04:11.175615+00:00
-- url     : https://prove2.me/theorems/aff77315-71cd-5622-add6-5cb8b504a45d
-- title:
--   Hecke Sup St: tie In const
-- statement:
--   The Hecke Sup St construction uses the tie In const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/HeckeThetaIntegrals/HkSupSizedOfHkSup.lean#L68-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/HeckeThetaIntegrals/HkSupSizedOfHkSup.lean#L68-L73

import Mathlib
import Definitions.hex_62.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HeckeSupportLattices
import Definitions.hex_c7.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealPoints
import Definitions.hex_b0.hex_04.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaTranslateRangeGap
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_HkSupSizedOfHkSup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeckeSupSt
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.L2.Pj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalLatticeThetaValues
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {T : CoreJ D} [iA : Algebra T.Q.c.F D.what₂.LL] {R : RealDat D A T.Q.c.F}
  {κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)} {v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec}

theorem GlobalTheory.HeckeSupSt.tieIn_const (ht : TieIn T R κ v₀) (c' : ∀ (j : ℕ) (σ : T.Q.c.F →+* ℂ), (T.U j σ).Comp → ℂ)
    (h : ∀ j, InR D j → ∀ σ, GoodEmb T.Q.c σ → CUnit (c' j σ)) :
    @TieIn D G _ _ Pl0 T0 A { T with cE := c' } iA R κ v₀ := by sorry
