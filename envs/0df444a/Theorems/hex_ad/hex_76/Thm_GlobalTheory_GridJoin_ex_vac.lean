-- Prove2me | Theorems.hex_ad.hex_76.Thm_GlobalTheory_GridJoin_ex_vac
-- name    : GlobalTheory.GridJoin.ex_vac
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:01:28.729428+00:00
-- url     : https://prove2.me/theorems/ad768356-131f-518a-91be-22cca86794af
-- title:
--   Grid Join: ex vac
-- statement:
--   The Grid Join construction uses the ex vac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsOrthogonalSumLatticeSameLatticedSpace.lean#L215-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsOrthogonalSumLatticeSameLatticedSpace.lean#L215-L236

import Mathlib
import Definitions.hex_d5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NodeAgree
import Definitions.hex_66.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReLatSelf
import Definitions.hex_fc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOrthogonalSumLatticeSameLatticedSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped Pointwise TensorProduct InnerProductSpace nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GridJoin
open GlobalTheory.ChiGrid GlobalTheory.VolRatioCompare
variable {D : D7}
variable {T : Type} {L : LevCh D T} {sc : Consts}
variable {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}

theorem GlobalTheory.GridJoin.ex_vac {X X' Y Y' : LSp D} (h : SameL X X') (h' : SameL Y Y') (𝔪 : Ideal (𝓞 D.host.E))
    {s : D.what₂.Tau → Matrix (Fin X.sp.rank) (Fin X.sp.rank) ℂ} {s' : D.what₂.Tau → Matrix (Fin X'.sp.rank) (Fin X'.sp.rank) ℂ}
    (e : HEq s' s) {u : D.what₂.Tau → Matrix (Fin Y.sp.rank) (Fin Y.sp.rank) ℂ}
    {u' : D.what₂.Tau → Matrix (Fin Y'.sp.rank) (Fin Y'.sp.rank) ℂ} (e' : HEq u' u)
    (f : WO (negSp X.sp) Y.sp → ℂ) (c : Cos X.lat Y.lat 𝔪 → WO (negSp X.sp) Y.sp → ℂ) :
    ∃ (f' : WO (negSp X'.sp) Y'.sp → ℂ) (c' : Cos X'.lat Y'.lat 𝔪 → WO (negSp X'.sp) Y'.sp → ℂ), HEq f' f ∧
      (∀ κ', ∃ κ, HEq (c' κ') (c κ)) ∧ (∀ κ, ∃ κ', HEq (c' κ') (c κ)) ∧
      (IsVacO ψ θ (negSp X.sp) Y.sp (fun τ => -s τ) u (X.lat : Set _) (Y.lat : Set _) f →
        IsVacO ψ θ (negSp X'.sp) Y'.sp (fun τ => -s' τ) u' (X'.lat : Set _) (Y'.lat : Set _) f') ∧
      ∀ i : AE D, (∀ κ, IsThetaAt ψ (symplO _ _) (heisO ψ _ _) i
          (latO (negSp X.sp) Y.sp (X.lat : Set _) (Y.lat : Set _) fun _ => True) 1 f (cosInd i κ) (c κ)) →
        ∀ κ, IsThetaAt ψ (symplO _ _) (heisO ψ _ _) i
          (latO (negSp X'.sp) Y'.sp (X'.lat : Set _) (Y'.lat : Set _) fun _ => True) 1 f' (cosInd i κ) (c' κ) := by sorry
