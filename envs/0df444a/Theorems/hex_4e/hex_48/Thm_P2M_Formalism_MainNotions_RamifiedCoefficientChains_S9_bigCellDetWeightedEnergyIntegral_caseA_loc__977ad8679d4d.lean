-- Prove2me | Theorems.hex_4e.hex_48.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_bigCellDetWeightedEnergyIntegral_caseA_loc__977ad8679d4d
-- name    : P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_bigCellDetWeightedEnergyIntegral_caseA_loc__977ad8679d4d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T13:45:37.50058+00:00
-- url     : https://prove2.me/theorems/4e48a868-81b8-5c53-9973-1894d5482dec
-- title:
--   P2 M Formalism Main Notions Ramified Coefficient Chains S9 big Cell Det Weighted Energy Integral case A loc  977ad8679d4d: P2 M Formalism Main Notions Ramified Coefficient Chains S9 big Cell Det Weigh
-- statement:
--   The P2 M Formalism Main Notions Ramified Coefficient Chains S9 big Cell Det Weighted Energy Integral case A loc  977ad8679d4d construction uses the P2 M Formalism Main Notions Ramified Coefficient Chains S9 big Cell Det Weighted Energy Integral case A loc  977ad8679d4d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/UniformizerClauseOfAdmitted.lean#L28-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/UniformizerClauseOfAdmitted.lean#L28-L36

import Mathlib
import Definitions.hex_e5.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpRules
import Definitions.hex_72.hex_d8.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSDivMem
import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExistsXPowMul
import Definitions.hex_eb.hex_24.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_PtTransRec
import Definitions.hex_52.hex_cf.Def_Formalism_SharpRestriction_LevelLetterCocycles_TruncationClauseOfLatticeHypotheses
import Definitions.hex_da.hex_8c.Def_Formalism_SharpRestriction_LevelLetterCocycles_DlOfQp
import Definitions.hex_79.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingHypothesesOfCrystalline
import Definitions.hex_66.hex_4c.Def_Formalism_SharpRestriction_LevelLetterCocycles_EvaluationAtUniformizerPower
import Definitions.hex_9e.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalizationQuotientSeparatedDvd
import Definitions.hex_3c.hex_67.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsFracOL
import Definitions.hex_29.hex_f8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpsInLetterOfEvenIndex
import Definitions.hex_6a.hex_fa.Def_Formalism_SharpRestriction_LevelLetterCocycles_At0HomApply
import Definitions.hex_53.hex_8a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CompleteMax
import Definitions.hex_7a.hex_aa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingClausesAtUniformizer
import Definitions.hex_d5.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowerCongruenceOfAdmitted
import Definitions.hex_f0.hex_ae.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_IsAdicCompleteOfLe
import Definitions.hex_95.hex_9e.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniformizerClauseOfAdmitted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.bigCellDetWeightedEnergyIntegral
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9
variable (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F)
variable {CR CA CB CK : ℝ}

theorem P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_bigCellDetWeightedEnergyIntegral_caseA_loc__977ad8679d4d {l : ℕ} [Fact l.Prime] {K LL : Loc.FinExt l} (hg : Loc.Good K 1 LL)
    (hCA : Formalism.MainNotions.LiftingTheory.CaseA ((HW l).W K 1 LL hg)) : Loc.CaseA K LL := by sorry

alias «Formalism».«MainNotions».«RamifiedCoefficientChains».«S9».«bigCellDetWeightedEnergyIntegral».«caseA_loc'» := P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_bigCellDetWeightedEnergyIntegral_caseA_loc__977ad8679d4d
