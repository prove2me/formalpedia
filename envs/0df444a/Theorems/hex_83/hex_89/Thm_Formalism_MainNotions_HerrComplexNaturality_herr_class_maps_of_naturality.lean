-- Prove2me | Theorems.hex_83.hex_89.Thm_Formalism_MainNotions_HerrComplexNaturality_herr_class_maps_of_naturality
-- name    : Formalism.MainNotions.HerrComplexNaturality.herr_class_maps_of_naturality
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T20:19:43.34226+00:00
-- url     : https://prove2.me/theorems/8389cac6-51ef-5a43-9bf3-dc418718611d
-- title:
--   Herr Complex Naturality: herr class maps of naturality
-- statement:
--   The Herr Complex Naturality construction uses the herr class maps of naturality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/HerrClassFieldOfNorms.lean#L50-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/HerrClassFieldOfNorms.lean#L50-L51

import Mathlib
import Definitions.hex_0e.hex_9f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ClassMapInjectiveBijectiveNorms
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_7b.hex_32.Def_Formalism_SharpRestriction_LevelLetterCocycles_GammaSemisimpleLocalOfConsequences
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_a7.hex_b3.Def_Formalism_SharpRestriction_LevelLetterCocycles_HerrCohomologyExtensions
import Definitions.hex_87.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_ElementDenominator
import Definitions.hex_25.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_HerrClassFieldOfNorms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.HerrComplexNaturality
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc

theorem Formalism.MainNotions.HerrComplexNaturality.herr_class_maps_of_naturality (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (h1 : HerrNaturality D HW F) (h2 : HerrExtensionUpToUnit D HW F) : Formalism.MainNotions.ElementDenominator.HerrClassMapsLocal D HW F := by sorry
