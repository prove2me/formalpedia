-- Prove2me | Theorems.hex_89.hex_70.Thm_Formalism_MainNotions_OnePlaceEstimates_Adm_of
-- name    : Formalism.MainNotions.OnePlaceEstimates.Adm_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:08:37.02953+00:00
-- url     : https://prove2.me/theorems/89702634-c232-5e40-bc05-a31aa65d36f7
-- title:
--   One Place Estimates: Adm of
-- statement:
--   The One Place Estimates construction uses the Adm of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/ResidualIrreducibilityFormsEquivalent.lean#L203-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/ResidualIrreducibilityFormsEquivalent.lean#L203-L211

import Definitions.hex_06.hex_f8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChoiceOfModulusAndDiscriminant
import Definitions.hex_96.hex_d1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialRules
import Definitions.hex_46.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialChainStatements
import Definitions.hex_26.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEstimateTheorem
import Definitions.hex_e1.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_HereditaryPositivity
import Definitions.hex_93.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialLemmaE
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_c8.hex_aa.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ResidualIrreducibilityFormsEquivalent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions

theorem Formalism.MainNotions.OnePlaceEstimates.Adm_of (D : Formalism.BasicNotions.D7) (Gm : HereditaryPositivity.GM) (CB Co Cd C0 CA Cg₁ Cg₂ c C₁ : ℝ) (Ks : ℕ)
    (E₀ Eg E₁ E₂ E₃ Cs C₃ Ch Cg Cq : ℝ) (h : ChoiceOfModulusAndDiscriminant.aux₃ D CB) (hE : RadialRuleConsequences.Conclusion2 D C0 CA)
    (hb : HereditaryPositivity.aux₃ D Gm Ks E₀ Eg E₁ E₂ E₃) (hR : OnePlaceEstimates.Rest D Gm CB Co Cd Cg₁ Cg₂ c C₁ Cs C₃)
    (h22 : OnePlaceEstimates.adm22 D Ch Cg Cq) :
    OnePlaceEstimates.admitted D Gm CB Co Cd C0 CA Cg₁ Cg₂ c C₁ Ks E₀ Eg E₁ E₂ E₃ Cs C₃ Ch Cg Cq := by sorry
