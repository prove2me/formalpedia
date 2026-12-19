-- Prove2me | Theorems.hex_a6.hex_09.Thm_PositivityTheory_Gud_Symm_Pf_multiset_of_equiv
-- name    : PositivityTheory.Gud.Symm.Pf.multiset_of_equiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T00:45:17.406604+00:00
-- url     : https://prove2.me/theorems/a609528c-92b5-5261-a303-af4597f68507
-- title:
--   Pf: multiset of equiv
-- statement:
--   The Pf construction uses the multiset of equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitaryDualGL/GenericUnitaryDual/PSLang.lean#L28-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitaryDualGL/GenericUnitaryDual/PSLang.lean#L28-L42

import Mathlib
import Definitions.hex_55.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsComplementaryProductOfIsCuspidal_082c08aa1e1eebec
import Definitions.hex_e8.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LanglandsQuotientOfSpehTypeProductIsL
import Definitions.hex_55.hex_5d.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnitaryDualGLOfTwo
import Definitions.hex_4d.hex_cb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_Outright
import Definitions.hex_cb.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_GenericUnitaryDual_PSLang
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel
open PositivityTheory PositivityTheory.Gud PositivityTheory.Gud.Symm PositivityTheory.Gud.Symm.Pf
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.Gud.Symm.Pf.multiset_of_equiv [CharZero k] {h N : ℕ} (Γ : Fin h → Segment k) (y : Fin h → IrrGL k) (t t' : Fin h → ℝ)
    (hL : ∀ j, IsLSeg (Γ j) (y j).rep)
    (hp : ∀ i j, ¬ ((Γ i).nu (t i : ℂ)).Precedes ((Γ j).nu (t j : ℂ)))
    (hp' : ∀ i j, ¬ ((Γ i).nu (t' i : ℂ)).Precedes ((Γ j).nu (t' j : ℂ)))
    (hd : ∑ j, ((y j).nu (t j)).1 = N) (hd' : ∑ j, ((y j).nu (t' j)).1 = N)
    (e : Nonempty ((prodIrr (fun j => (y j).nu (t j)) hd).Equiv (prodIrr (fun j => (y j).nu (t' j)) hd'))) :
    (Finset.univ.val.map fun j => (Γ j).nu (t j : ℂ)) = Finset.univ.val.map fun j => (Γ j).nu (t' j : ℂ) := by sorry
