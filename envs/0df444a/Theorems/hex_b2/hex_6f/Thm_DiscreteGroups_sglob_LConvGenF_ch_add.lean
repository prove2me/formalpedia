-- Prove2me | Theorems.hex_b2.hex_6f.Thm_DiscreteGroups_sglob_LConvGenF_ch_add
-- name    : DiscreteGroups.sglob.LConvGenF.ch_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:24:13.947444+00:00
-- url     : https://prove2.me/theorems/b26f53f3-7311-5462-9053-f8d7232e6dc1
-- title:
--   LConv Gen F: ch add
-- statement:
--   The LConv Gen F construction uses the ch add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/MulMemBall.lean#L87-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/MulMemBall.lean#L87-L88

import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_6e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WhittakerFunctionalTorusValuationBound
import Definitions.hex_f8.hex_02.Def_Development_DiscreteGroups_GlobalIrreducibility_MulMemBall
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

theorem DiscreteGroups.sglob.LConvGenF.ch_add (ψ : AddChar k Circle) (a b : k) : ((ψ (a + b) : Circle) : ℂ) = (ψ a : ℂ) * (ψ b : ℂ) := by sorry
