-- Prove2me | Theorems.hex_86.hex_e6.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_wuniq
-- name    : Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData.wuniq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:46:30.494741+00:00
-- url     : https://prove2.me/theorems/86e60e7e-2b54-55c9-965d-d0cff3459970
-- title:
--   truncated Series Data: wuniq
-- statement:
--   The truncated Series Data construction uses the wuniq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/HermFlagUnipotentAnisotropicVectorSubMem.lean#L834-L841
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/HermFlagUnipotentAnisotropicVectorSubMem.lean#L834-L841

import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Definitions.hex_71.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_CompleteOfPow
import Definitions.hex_70.hex_3d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntegerSpanGenerators
import Definitions.hex_3e.hex_62.Def_Formalism_SharpRestriction_LevelLetterCocycles_HermFlagUnipotentAnisotropicVectorSubMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.UnusedSlot80.Relay2 PowerSeries
variable {O : Type} [CommRing O] [IsLocalRing O]
variable [IsAdicComplete (IsLocalRing.maximalIdeal O) O]

theorem Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData.wuniq {l : ℕ} (hlm : ((l : ℕ) : O) ∈ IsLocalRing.maximalIdeal O) (M X : ℕ) (P : Polynomial O)
    (hP : P.degree < ((M + X : ℕ) : WithBot ℕ)) (H : PowerSeries O)
    (h : (P : PowerSeries O) = Gd l M X * H) : P = 0 := by sorry
