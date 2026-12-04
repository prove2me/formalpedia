-- Prove2me | Theorems.hex_97.hex_d4.Thm_PositivityTheory_Gud_Symm_Pf_contragredient_product_of_pairs
-- name    : PositivityTheory.Gud.Symm.Pf.contragredient_product_of_pairs
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T05:42:46.94671+00:00
-- url     : https://prove2.me/theorems/97d48e97-51cd-59a1-82c0-9315f341d47a
-- title:
--   Pf: contragredient product of pairs
-- statement:
--   The Pf construction uses the contragredient product of pairs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitaryDualGL/GenericUnitaryDual/PS_conj.lean#L136-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitaryDualGL/GenericUnitaryDual/PS_conj.lean#L136-L139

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

theorem PositivityTheory.Gud.Symm.Pf.contragredient_product_of_pairs {h N : ℕ} (x y : Fin h → IrrGL k) (H : ∀ a, C1 (x a) (y a)) (hd : ∑ j, (x j).1 = N)
    (hi : (prodIrr x hd).IsIrreducible) (hu : IsUnitarisable (prodIrr x hd)) :
    ∃ hd' : ∑ j, (y j).1 = N, Nonempty ((contra (prodIrr x hd)).Equiv (prodIrr y hd')) := by sorry
