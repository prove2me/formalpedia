-- Prove2me | Theorems.hex_60.hex_74.Thm_DiscreteGroups_sglob_LConv_isTestFun_mul
-- name    : DiscreteGroups.sglob.LConv.isTestFun_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:17:06.336125+00:00
-- url     : https://prove2.me/theorems/60745dbf-b571-541b-be0a-562868c46a43
-- title:
--   LConv: is Test Fun mul
-- statement:
--   The LConv construction uses the is Test Fun mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvSepM.lean#L390-L400
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvSepM.lean#L390-L400

import Mathlib
import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_eb.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvSepM
import Theorems.hex_40.hex_72.Thm_GroundTheory_Automorphic_GLnLocal_isCompact_congruenceSubgroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.LocLanglands GlobalTheory.Whittaker Topology
open GroundTheory.Automorphic.GLnLocal (congruenceSubgroup isOpen_congruenceSubgroup isCompact_congruenceSubgroup)
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}
variable (ψ : AddChar k Circle)
variable {ψ}

theorem DiscreteGroups.sglob.LConv.isTestFun_mul (x : WT (m := m) ψ) (W : GL (Fin m) k → ℂ)
    (hW : ∀ u ∈ unipB k (Fin m), ∀ g, W (u * g) = (ψ⁻¹ (superDiag u) : ℂ) * W g) (hlc : IsLocallyConstant W) :
    IsTestFun fun g => (x : GL (Fin m) k → ℂ) g * W g := by sorry
