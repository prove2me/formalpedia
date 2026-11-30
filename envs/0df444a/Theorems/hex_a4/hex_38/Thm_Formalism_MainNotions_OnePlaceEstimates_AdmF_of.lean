-- Prove2me | Theorems.hex_a4.hex_38.Thm_Formalism_MainNotions_OnePlaceEstimates_AdmF_of
-- name    : Formalism.MainNotions.OnePlaceEstimates.AdmF_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:56:20.29947+00:00
-- url     : https://prove2.me/theorems/a43886a0-51cc-562e-a31c-1291150d1e5f
-- title:
--   One Place Estimates: Adm F of
-- statement:
--   The One Place Estimates construction uses the Adm F of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/ResidualIrreducibilityFormsEquivalent.lean#L431-L468
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/ResidualIrreducibilityFormsEquivalent.lean#L431-L468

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
variable {CB Co Cd Cs Cg₁ Cg₂ c C₁ : ℝ}
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)

theorem Formalism.MainNotions.OnePlaceEstimates.AdmF_of (Gm : HereditaryPositivity.GM) (Ks : ℕ) (C0 CA E₀ Eg E₁ E₂ E₃ Ss C₃ Ch Cg Cq : ℝ) (hCo : 0 < Co)
    (h25 : ChoiceOfModulusAndDiscriminant.FamilyTargetsAtConstants Fm CB) (h07c : RadialRuleConsequences.ConclusionF2 Fm C0 CA) (h07b : HereditaryPositivity.OrbitValuationBound Fm Gm Ks E₀ Eg E₁ E₂ E₃)
    (hX : PX.S1 CB Co Cd Cs Cg₁ Cg₂) (hd : ∀ x (i : Fm.Ix x), PX.decay (Fm.D x i) c C₁)
    (h71 : ∀ x (i : Fm.Ix x), PX.LettersOnCells (Fm.D x i) CB)
    (hs : ∀ x (i : Fm.Ix x), PX.shortGrids (Fm.D x i) Gm CB Ss C₃)
    (h3d : ∀ x (i : Fm.Ix x), PX.s3d0 (Fm.D x i) Ch Cg Cq) (hL : PX.ClassicalAnalysisAndRepresentationTheorems) :
    OnePlaceEstimates.AdmF Fm Gm CB Co Cd C0 CA Cg₁ Cg₂ c C₁ Ks E₀ Eg E₁ E₂ E₃ Ss C₃ Ch Cg Cq := by sorry
