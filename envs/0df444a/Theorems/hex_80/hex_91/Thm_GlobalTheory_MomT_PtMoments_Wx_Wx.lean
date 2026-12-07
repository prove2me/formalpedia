-- Prove2me | Theorems.hex_80.hex_91.Thm_GlobalTheory_MomT_PtMoments_Wx_Wx
-- name    : GlobalTheory.MomT.PtMoments.Wx_Wx
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T20:49:27.492691+00:00
-- url     : https://prove2.me/theorems/8091d6d8-b212-58d9-9bee-1fb5afdfcfa0
-- title:
--   Pt Moments: Wx Wx
-- statement:
--   The Pt Moments construction uses the Wx Wx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ContinuousToZModComp.lean#L243-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ContinuousToZModComp.lean#L243-L257

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_3d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeisenbergCocycleFormIntegralSelfDual
import Definitions.hex_0d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeylHeisenbergOperatorCalculusRational
import Definitions.hex_93.hex_27.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MonomialEqSumJet
import Definitions.hex_c0.hex_73.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdmissibleLatticeBasisExistsStatement
import Definitions.hex_74.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicNumbersPadicPlacesFactsStatement
import Definitions.hex_a6.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsLocallyConstantToZModPow
import Definitions.hex_c5.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RatIntOfIsIntegral
import Definitions.hex_7d.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FieldIsoLatticesFormTaylorCorrespondStatement
import Definitions.hex_e9.hex_46.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousToZModComp
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_72.hex_80.Thm_GlobalTheory_MomT_Heis_Wx_Wx

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.PtMoments
variable {D : D7} {X : Fields} (s : Seam D X) {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ)
  (cD : D.what₂.Tau → ℂ) {a b : ℕ}
variable {s} (hs : s.Ok)
include hs

theorem GlobalTheory.MomT.PtMoments.Wx_Wx {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b))
    (Y t : HomE X.E a b) (n : ℤ) (hn : coc (ambOf s B χ cD) Y Y = n) :
    Wx (ambOf s B χ cD) Y (Wx (ambOf s B χ cD) t ((ambOf s B χ cD).e a b N N')) = fun z =>
      alV (ambOf s B χ cD).d (ambOf s B χ cD).sc (emb (ambOf s B χ cD) t) *
        TaylorLogMetric.Wop D (TaylorLogMetric.tor0 D cc δ) p (pu s (emb (ambOf s B χ cD) Y))
          (TaylorLogMetric.U D (TaylorLogMetric.tor0 D cc δ) (pu s (emb (ambOf s B χ cD) t)) (B.eNat χ a b (s.lat N) (s.lat N'))) (pu s z) := by sorry
