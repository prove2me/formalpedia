-- Prove2me | Theorems.hex_7f.hex_f1.Thm_DiscreteGroups_T1_G_integral_mul_right_fd
-- name    : DiscreteGroups.T1.G.integral_mul_right_fd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:30:38.888487+00:00
-- url     : https://prove2.me/theorems/7ff186d1-9b31-545a-9bf7-443489b27c8c
-- title:
--   G: integral mul right fd
-- statement:
--   The G construction uses the integral mul right fd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/IntegralMulRightFd.lean#L60-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/IntegralMulRightFd.lean#L60-L81

import Definitions.hex_7d.hex_02.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RSplitCore2
import Definitions.hex_7e.hex_d2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_OnlyIsotropic
import Definitions.hex_ab.hex_44.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_IntegralMulRightFd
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
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC Formalism.L2.Host PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.Desc
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G
attribute [local instance] borelH
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem DiscreteGroups.T1.G.integral_mul_right_fd (D : Dom E n 0) (h : H E n 0) (f : H E n 0 → ℂ)
    (hf : ∀ (γ : ratH E n 0) x, f ((γ : H E n 0) * x) = f x) :
    ∫ x, f (x * h) ∂D.ν = ∫ x, f x ∂D.ν := by sorry
