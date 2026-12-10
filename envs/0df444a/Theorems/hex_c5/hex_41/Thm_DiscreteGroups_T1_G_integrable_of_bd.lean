-- Prove2me | Theorems.hex_c5.hex_41.Thm_DiscreteGroups_T1_G_integrable_of_bd
-- name    : DiscreteGroups.T1.G.integrable_of_bd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T08:25:06.166186+00:00
-- url     : https://prove2.me/theorems/c541ebcb-0741-5b14-9666-0221fd944be9
-- title:
--   G: integrable of bd
-- statement:
--   The G construction uses the integrable of bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/IntegrableOfBd.lean#L114-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/IntegrableOfBd.lean#L114-L126

import Definitions.hex_ab.hex_44.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_IntegralMulRightFd
import Definitions.hex_fa.hex_e7.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_LogAbsEqLogIdeleNorm
import Definitions.hex_a5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieDerivativeL2InnerProduct
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_38.hex_cf.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PPrAut
import Definitions.hex_39.hex_fd.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_IntegrableOfBd
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.all false
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC Formalism.L2.Host PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.Desc GlobalTheory.ExpDeriv
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G
attribute [local instance] borelH
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem DiscreteGroups.T1.G.integrable_of_bd (D : Dom E n 0) {f : H E n 0 → ℂ} (hf : Continuous f) {S : Set (H E n 0)}
    (hS : D.ν S < ⊤) {C : ℝ} (h : ∀ x, ‖f x‖ ≤ C ∧ (x ∉ S → f x = 0)) : Integrable f D.ν := by sorry
