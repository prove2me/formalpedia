-- Prove2me | Theorems.hex_69.hex_d6.Thm_PositivityTheory_Gud_Symm_Pf_conj_side
-- name    : PositivityTheory.Gud.Symm.Pf.conj_side
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T05:42:19.107558+00:00
-- url     : https://prove2.me/theorems/69d64f8f-086b-5716-b1ee-665a173fe0b4
-- title:
--   Pf: conj side
-- statement:
--   The Pf construction uses the conj side property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitaryDualGL/GenericUnitaryDual/PS_conj.lean#L153-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitaryDualGL/GenericUnitaryDual/PS_conj.lean#L153-L160

import Mathlib
import Definitions.hex_55.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsComplementaryProductOfIsCuspidal_082c08aa1e1eebec
import Definitions.hex_9f.hex_02.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_LSegJacquet
import Definitions.hex_a7.hex_e6.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_ConjDual
import Definitions.hex_22.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_ConjProd
import Definitions.hex_70.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParabolicInductionInStagesProductOfProducts
import Definitions.hex_46.hex_25.Def_BuildAid_D4
import Definitions.hex_80.hex_c7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_GenericUnitaryDual_PS_conj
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
open PositivityTheory.RgGu.NR (ConjEquiv)
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open GlobalTheory.ProdFlatten

theorem PositivityTheory.Gud.Symm.Pf.conj_side (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) {h N : ℕ} (δ : Fin h → IrrGL k) (s : Fin h → ℝ)
    (hδu : ∀ j, IsUnitarisable (δ j).rep) (hd : ∑ j, ((δ j).nu (s j)).1 = N)
    (hi : (prodIrr (fun j => (δ j).nu (s j)) hd).IsIrreducible)
    (hu : IsUnitarisable (prodIrr (fun j => (δ j).nu (s j)) hd)) :
    ∃ hd' : ∑ j, ((Zc.dualCl (δ j)).nu (s j)).1 = N,
      Nonempty ((contra (prodIrr (fun j => (δ j).nu (s j)) hd)).Equiv
        (prodIrr (fun j => (Zc.dualCl (δ j)).nu (s j)) hd')) := by sorry
