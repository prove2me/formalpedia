-- Prove2me | Theorems.hex_9f.hex_92.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_LocalLemmasFromLiterature_laurent_clause_of_admitted__a25e1fd2410d
-- name    : P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_LocalLemmasFromLiterature_laurent_clause_of_admitted__a25e1fd2410d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:02:52.269554+00:00
-- url     : https://prove2.me/theorems/9f92993c-a5b2-5232-8a51-1ca50d466112
-- title:
--   P2 M Formalism Main Notions Ramified Coefficient Chains S9 Local Lemmas From Literature laurent clause of admitted  a25e1fd2410d: P2 M Formalism Main Notions Ramified Coefficient Chains S9 Local Lemma
-- statement:
--   The P2 M Formalism Main Notions Ramified Coefficient Chains S9 Local Lemmas From Literature laurent clause of admitted  a25e1fd2410d construction uses the P2 M Formalism Main Notions Ramified Coefficient Chains S9 Local Lemmas From Literature laurent clause of admitted  a25e1fd2410d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/UniformizerClauseOfAdmittedAlt.lean#L41-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/UniformizerClauseOfAdmittedAlt.lean#L41-L42

import Mathlib
import Definitions.hex_fb.hex_79.Def_Formalism_SharpRestriction_LevelLetterCocycles_CocyclesToWachVectorsBoundOfExtTool
import Definitions.hex_86.hex_df.Def_Formalism_SharpRestriction_LevelLetterCocycles_FirstLiftOfUniformizerClause
import Definitions.hex_4d.hex_57.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondLiftOfHypotheses
import Definitions.hex_41.hex_bc.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExtDataExtTool
import Definitions.hex_66.hex_4c.Def_Formalism_SharpRestriction_LevelLetterCocycles_EvaluationAtUniformizerPower
import Definitions.hex_fa.hex_a2.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalClauseOfFrobeniusHyps
import Definitions.hex_28.hex_ba.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_LemKD
import Definitions.hex_de.hex_6d.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_FilDimOf
import Definitions.hex_72.hex_d8.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSDivMem
import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExistsXPowMul
import Definitions.hex_9e.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalizationQuotientSeparatedDvd
import Definitions.hex_3c.hex_67.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsFracOL
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_14.hex_27.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsGenerators
import Definitions.hex_87.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_ElementDenominator
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
import Definitions.hex_53.hex_8a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CompleteMax
import Definitions.hex_52.hex_cf.Def_Formalism_SharpRestriction_LevelLetterCocycles_TruncationClauseOfLatticeHypotheses
import Definitions.hex_39.hex_d9.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniformizerClauseOfAdmittedAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.LocalLemmasFromLiterature
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9
variable (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F)
variable {CR CA CB CK : ℝ}

theorem P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_LocalLemmasFromLiterature_laurent_clause_of_admitted__a25e1fd2410d (hA : admitted D HW F Cm CR CA CB CK) : Formalism.MainNotions.DeltaInvariantLattices.P4 D HW F Cm := by sorry

alias «Formalism».«MainNotions».«RamifiedCoefficientChains».«S9».«LocalLemmasFromLiterature».«laurent_clause_of_admitted'» := P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_LocalLemmasFromLiterature_laurent_clause_of_admitted__a25e1fd2410d
