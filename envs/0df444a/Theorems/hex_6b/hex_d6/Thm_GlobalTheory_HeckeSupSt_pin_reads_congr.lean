-- Prove2me | Theorems.hex_6b.hex_d6.Thm_GlobalTheory_HeckeSupSt_pin_reads_congr
-- name    : GlobalTheory.HeckeSupSt.pin_reads_congr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:04:43.273527+00:00
-- url     : https://prove2.me/theorems/6bd6fb44-c3c2-5d64-ab22-09a479438d7f
-- title:
--   Hecke Sup St: pin reads congr
-- statement:
--   The Hecke Sup St construction uses the pin reads congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/HeckeThetaIntegrals/HkSupSizedOfHkSup.lean#L58-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/HeckeThetaIntegrals/HkSupSizedOfHkSup.lean#L58-L66

import Mathlib
import Definitions.hex_62.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HeckeSupportLattices
import Definitions.hex_c7.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealPoints
import Definitions.hex_b0.hex_04.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaTranslateRangeGap
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_HkSupSizedOfHkSup
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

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

theorem GlobalTheory.HeckeSupSt.pin_reads_congr (nW : Fin D.R.m → ℕ)
    (FW : ∀ i, Arith.FormsL D.what₂.LL T.Q.c.F (Fin (nW i) → D.what₂.LL) (fun σ => (R.HW i σ).H) G)
    (mu : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers D.what₂.LL) → T0)
    (twPl : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers D.what₂.LL))) (kap : ℝ)
    (lam : Fin D.R.m → T0 → A.fam.base.Ix → NumberField.InfinitePlace D.what₂.LL → ℝ)
    (i : Fin D.R.m) (σ : T.Q.c.F →+* ℂ) (hV : T.V ((i : ℕ) + 1) σ = Wc D i) (w : WeightFamilies.Wt D ((i : ℕ) + 1)) :
    (FramePin T { R with nW := nW, FW := FW, mu := mu, twPl := twPl, kap := kap, lam := lam } i σ hV ↔ FramePin T R i σ hV) ∧
    (ReadsAt T { R with nW := nW, FW := FW, mu := mu, twPl := twPl, kap := kap, lam := lam } i σ hV w ↔ ReadsAt T R i σ hV w) := by sorry
