-- Prove2me | Theorems.hex_5a.hex_fb.Thm_Ad3P_CuspidalityAtInfinity_phi_loc
-- name    : Ad3P.CuspidalityAtInfinity.phi_loc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T01:34:57.369472+00:00
-- url     : https://prove2.me/theorems/5afb8548-6fbf-57a0-8fdc-15be7d4d5142
-- title:
--   Cuspidality At Infinity: phi loc
-- statement:
--   The Cuspidality At Infinity construction uses the phi loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/CyclicCharacterEigen/FinsumOfIntegral.lean#L607-L658
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/CyclicCharacterEigen/FinsumOfIntegral.lean#L607-L658

import Definitions.hex_67.hex_96.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_CyclicCharacterEigen_PropEG
import Definitions.hex_01.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_PCuspSSDB
import Definitions.hex_ca.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_CoeSmEqSymm
import Definitions.hex_8d.hex_b8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_SphZero
import Definitions.hex_9e.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_SphDict
import Definitions.hex_b6.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_MemIffLocal
import Definitions.hex_a6.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_PsiLoc
import Definitions.hex_04.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_HolRep
import Definitions.hex_98.hex_16.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CentralCharacters_QdetMemAdjSub
import Definitions.hex_03.hex_4f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_CyclicCharacterEigen_FinsumOfIntegral
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_a3.hex_05.Thm_Formalism_IndefR_Cx_CxCore_stable
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_98.hex_35.Thm_GlobalTheory_LocTriv_stable
import Theorems.hex_cb.hex_b1.Thm_GlobalTheory_SymLin_Rep_out
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial UpperTheory.V UpperTheory.V.Af Matrix
open Ad3P Ad3P.CuspidalityAtInfinity
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GlobalTheory.CuspRep (locGL finGL)
variable {V : Submodule ℂ (Ad3.G3 → ℂ)} (hV : Ad3.WhA V)

theorem Ad3P.CuspidalityAtInfinity.phi_loc (D : Ad3.Dat) (w : Ad3.Pl) (hg : UpperTheory.V.Af.Smo.GoodAt w (UpperTheory.V.Af.Smo.psiL w))
    (U : V →ₗ[ℂ] archSmooth ℚ 3)
    (hU2 : ∀ (W : V) h g, (U ⟨fun x => W.1 (x * h), hV.stable _ W.2 h⟩ : Ad3.G3 → ℂ) g = (U W : Ad3.G3 → ℂ) (g * h))
    (W : V) (hs : Ad3.SphAt D w W.1) :
    (∀ k ∈ GlobalTheory.LFun.KGL w 3, ∀ g, (U W : Ad3.G3 → ℂ) (g * finGL ℚ 3 (locGL ℚ 3 w k)) = (U W : Ad3.G3 → ℂ) g) ∧
    ∀ j ≤ 3, ∀ g, ∑ᶠ c : GL (Fin 3) (Ad3.Qv w) ⧸ GlobalTheory.LFun.KGL w 3,
      Formalism.UG.Tj ℂ 3 (Formalism.UG.Ov ℚ w) (uz w) j c.out * (U W : Ad3.G3 → ℂ) (g * finGL ℚ 3 (locGL ℚ 3 w c.out)) =
        GlobalTheory.LFun.satEig (Formalism.UG.qV ℚ w) 3 {D.ν w (unifUnit (Ad3.Qv w)), 1, (D.ν w (unifUnit (Ad3.Qv w)))⁻¹} j *
          (U W : Ad3.G3 → ℂ) g := by sorry
