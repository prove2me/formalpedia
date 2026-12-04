-- Prove2me | Theorems.hex_69.hex_4f.Thm_GlobalTheory_admissibleArcDatum_gives_arcProperty
-- name    : GlobalTheory.admissibleArcDatum_gives_arcProperty
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:46:34.504194+00:00
-- url     : https://prove2.me/theorems/694ffdd9-70ca-53e6-b090-299bbdd2a8a4
-- title:
--   Global Theory: admissible Arc Datum gives arc Property
-- statement:
--   The Global Theory construction uses the admissible Arc Datum gives arc Property property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleArcDatumGivesArcProperty.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleArcDatumGivesArcProperty.lean#L10-L12

import Mathlib
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_6c.hex_af.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesFinal
import Definitions.hex_75.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleArcDatumGivesArcProperty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory

theorem GlobalTheory.admissibleArcDatum_gives_arcProperty : ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F),
    UnusedSlot80.AdmArcA D HW F Cm → DeltaInvariantLattices.WachLatticeFreeGlobal D HW F → RamifiedCoefficientChains.adm11 D → UnusedSlot80.ArcLiftingCoordinates D HW F Cm := by sorry
