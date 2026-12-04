-- Prove2me | Theorems.hex_8e.hex_34.Thm_PositivityTheory_Gud_Symm_Pf_cj_pr
-- name    : PositivityTheory.Gud.Symm.Pf.cj_pr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T05:42:00.318584+00:00
-- url     : https://prove2.me/theorems/8e345364-d02d-58df-806f-aa95b2d32a73
-- title:
--   Pf: cj pr
-- statement:
--   The Pf construction uses the cj pr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitaryDualGL/GenericUnitaryDual/PS_conj.lean#L125-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitaryDualGL/GenericUnitaryDual/PS_conj.lean#L125-L127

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

unseal GlobalTheory.ProdFlatten.pr

theorem PositivityTheory.Gud.Symm.Pf.cj_pr {h N : ℕ} (n : Fin h → ℕ) (c c' : ∀ a, IrrCl (GL (Fin (n a)) k)) (hd : ∑ j, n j = N)
    (hc : ∀ a, ConjEquiv (c a).rep.ρ (c' a).rep.ρ) : CjB (pr (fun a => ⟨n a, c a⟩) hd) (pr (fun a => ⟨n a, c' a⟩) hd) := by sorry
