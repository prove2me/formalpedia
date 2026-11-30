-- Prove2me | Theorems.hex_7b.hex_0d.Thm_Formalism_FourierDecayAlt_P_PBB_liftV_core
-- name    : Formalism.FourierDecayAlt.P.PBB.liftV_core
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:50:19.861148+00:00
-- url     : https://prove2.me/theorems/7b0dcaa8-44a9-577f-b525-40bf4b5a7482
-- title:
--   PBB: lift V core
-- statement:
--   The PBB construction uses the lift V core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBBLiftV.lean#L145-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBBLiftV.lean#L145-L264

import Definitions.hex_39.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleWordMemBoundedLetterLists
import Definitions.hex_cd.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBBLiftV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBB
open Finset Filter Topology NumberField MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)]

theorem Formalism.FourierDecayAlt.P.PBB.liftV_core (S : C.HidaSetting E Wp Wq) (Λ : ℕ → ℕ → Fin S.f → ℝ) (hpos : C.ThmPPos S)
    (hL : ∀ v, KB.LiftLoc S v fun b s => Λ b s v) (ε : ℝ) (hε : 0 < ε) (i s : ℕ) (hs1 : 1 ≤ s) (hsi : s ≤ i)
    (hir : i ≤ S.G.r) (w : S.W) (hcnt : S.base.cnt w + C.Kst ≤ S.Ntop) :
    ∃ θ : Finset (Fin S.f) → S.W × S.W → ℝ,
      (∀ A, TB.IsProb (S.base.Wb (S.base.cnt w + C.Kst) ×ˢ S.base.Wb (S.base.cnt w + C.Kst)) (θ A)) ∧
      ∀ (Y : Finset (TB.Pt E)) (κa κw κb : TB.Pt E → TB.Pt E → ℂ),
        (∀ h ∈ Y, TB.level h = i - s) → KB.BlockPSD Y Y κa κw κb →
        ∀ (t t' : Fin S.f → ℂ), (∀ v, t v ≠ 0) → (∀ v, t' v ≠ 0) → ∀ A : Finset (Fin S.f),
          (∏ v ∈ A, ‖(t v)⁻¹ - (t' v)⁻¹‖ ^ C.Kst) * ‖KB.NstV S ε i s w Y κw t t'‖ ≤
            (∏ v ∈ A, Λ (i - s + 1) s v ^ C.Kst) *
              ∑ x ∈ S.base.Wb (S.base.cnt w + C.Kst) ×ˢ S.base.Wb (S.base.cnt w + C.Kst), θ A x *
                (((KB.NstV S ε i s x.1 Y κa t t).re + (KB.NstV S ε i s x.2 Y κb t' t').re) / 2) := by sorry
