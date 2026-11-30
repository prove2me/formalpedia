-- Prove2me | Theorems.hex_b5.hex_82.Thm_P2M_PI_TermsAtPtFiniteW_CellW_map_smul__ec4bcfeae163
-- name    : P2M_PI_TermsAtPtFiniteW_CellW_map_smul__ec4bcfeae163
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:21:53.914741+00:00
-- url     : https://prove2.me/theorems/b5825ecd-ec0b-5450-8aa1-b8291aac906e
-- title:
--   P2 M PI Terms At Pt Finite W Cell W map smul  ec4bcfeae163: P2 M PI Terms At Pt Finite W Cell W map smul  ec4bcfeae163
-- statement:
--   The P2 M PI Terms At Pt Finite W Cell W map smul  ec4bcfeae163 construction uses the P2 M PI Terms At Pt Finite W Cell W map smul  ec4bcfeae163 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/CellMain.lean#L53-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/CellMain.lean#L53-L55

import Mathlib
import Definitions.hex_0a.hex_19.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_CellBlock
import Definitions.hex_fc.hex_33.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_CellMain
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.TermsAtPtFiniteW PI.TermsAtPtFiniteW.CellW
open NumberField Formalism.MainNotions.S Matrix
variable {E : Type} [Field E] [NumberField E]

theorem P2M_PI_TermsAtPtFiniteW_CellW_map_smul__ec4bcfeae163 {m n : Type*} (c : 𝓞 E) (X : Matrix m n (𝓞 E)) :
    (c • X).map (algebraMap (𝓞 E) E) = algebraMap (𝓞 E) E c • X.map (algebraMap (𝓞 E) E) := by sorry

alias «PI».«TermsAtPtFiniteW».«CellW».«map_smul'» := P2M_PI_TermsAtPtFiniteW_CellW_map_smul__ec4bcfeae163
