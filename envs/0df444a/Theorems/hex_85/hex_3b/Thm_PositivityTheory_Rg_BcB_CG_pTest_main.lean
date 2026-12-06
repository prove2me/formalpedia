-- Prove2me | Theorems.hex_85.hex_3b.Thm_PositivityTheory_Rg_BcB_CG_pTest_main
-- name    : PositivityTheory.Rg.BcB.CG.pTest_main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:51:08.597479+00:00
-- url     : https://prove2.me/theorems/853be0d1-b92b-5f9f-8d05-2bc98f98514a
-- title:
--   CG: p Test main
-- statement:
--   The CG construction uses the p Test main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PTestVeryCuspMulConst.lean#L220-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PTestVeryCuspMulConst.lean#L220-L301

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_ea.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthContinuousProperSublevel
import Definitions.hex_11.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PTestVeryCuspMulConst
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf finH)
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b n : ℕ}

theorem PositivityTheory.Rg.BcB.CG.pTest_main {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
    (fa : InfinitePlace E → G a → ℂ) (fb : InfinitePlace E → G b → ℂ) (ψ : Hf E a b → ℂ) (R r : ℝ)
    (U : Subgroup (Hf E a b)) (hR : 0 ≤ R)
    (ha : ∀ v, Continuous (fa v) ∧ VeryCusp (fa v) ∧ ∀ y, fa v y ≠ 0 → lg y.val ≤ R)
    (hb : ∀ v, Continuous (fb v) ∧ VeryCusp (fb v) ∧ ∀ y, fb v y ≠ 0 → lg y.val ≤ R)
    (hψs : HasCompactSupport ψ) (hUo : IsOpen (U : Set (Hf E a b)))
    (hψU : ∀ u ∈ U, ∀ h, ψ (u * h) = ψ h ∧ ψ (h * u) = ψ h)
    (hsz : ∀ h, ψ h ≠ 0 → logSize (finGL E a h.1) ≤ r ∧ logSize (finGL E b h.2) ≤ r)
    (hr₁ : ∀ d x h₂, ψ (gFin (PositivityTheory.Rg.Tf.Loc.twConj (thetaA E a) x (ratGL E a d)), h₂) ≠ 0 → IsRegD d)
    (hr₂ : ∀ d x h₁, ψ (h₁, gFin (PositivityTheory.Rg.Tf.Loc.twConj (thetaA E b) x (ratGL E b d))) ≠ 0 → IsRegD d) :
    IsTest2 (fun g : H E a b => (∏ v, fa v (gInf v g.1)) * (∏ v, fb v (gInf v g.2)) * ψ (hFin g))
      (2 * Fintype.card (InfinitePlace E) * R + r) ∧
    ∃ (U₁ : Subgroup (GL (Fin a) (Af E))) (U₂ : Subgroup (GL (Fin b) (Af E))), IsOpen (U₁ : Set (GL (Fin a) (Af E))) ∧
      IsOpen (U₂ : Set (GL (Fin b) (Af E))) ∧ ∀ u₁ ∈ U₁, ∀ u₂ ∈ U₂, ∀ g : H E a b,
        (∏ v, fa v (gInf v (finGL E a u₁ * g.1))) * (∏ v, fb v (gInf v (finGL E b u₂ * g.2))) *
            ψ (hFin (finGL E a u₁ * g.1, finGL E b u₂ * g.2)) =
          (∏ v, fa v (gInf v g.1)) * (∏ v, fb v (gInf v g.2)) * ψ (hFin g) ∧
        (∏ v, fa v (gInf v (g.1 * finGL E a u₁))) * (∏ v, fb v (gInf v (g.2 * finGL E b u₂))) *
            ψ (hFin (g.1 * finGL E a u₁, g.2 * finGL E b u₂)) =
          (∏ v, fa v (gInf v g.1)) * (∏ v, fb v (gInf v g.2)) * ψ (hFin g) := by sorry
