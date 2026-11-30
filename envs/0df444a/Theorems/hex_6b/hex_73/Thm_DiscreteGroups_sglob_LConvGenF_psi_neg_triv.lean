-- Prove2me | Theorems.hex_6b.hex_73.Thm_DiscreteGroups_sglob_LConvGenF_psi_neg_triv
-- name    : DiscreteGroups.sglob.LConvGenF.psi_neg_triv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:34:46.136706+00:00
-- url     : https://prove2.me/theorems/6b734228-b089-5494-83ee-778b6c86a2f2
-- title:
--   LConv Gen F: psi neg triv
-- statement:
--   The LConv Gen F construction uses the psi neg triv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/ExistsBallMem.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/ExistsBallMem.lean#L26-L30

import Definitions.hex_f8.hex_02.Def_Development_DiscreteGroups_GlobalIrreducibility_MulMemBall
import Definitions.hex_75.hex_cd.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsBallMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
open GlobalTheory.SplitWeil ValuativeRel
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConvGenF
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem DiscreteGroups.sglob.LConvGenF.psi_neg_triv {ψ : AddChar k Circle} {c : kˣ} (hc : HasConductor ψ c) {s : kˣ} {ξ : k}
    (hξ : ξ ∈ ball (c * s⁻¹)) {h : k} (hh : h ∈ ball s) : ψ (-(ξ * h)) = 1 := by sorry
