-- Prove2me | Theorems.hex_c0.hex_14.Thm_GlobalTheory_T_arcCoordinatesCaseA_of_admArcA_of_P1free_of_adm11
-- name    : GlobalTheory.T.arcCoordinatesCaseA_of_admArcA_of_P1free_of_adm11
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:56:49.588577+00:00
-- url     : https://prove2.me/theorems/c0148da4-1e75-5453-9eb4-0aa023617f52
-- title:
--   T: arc Coordinates Case A of adm Arc A of P1free of adm11
-- statement:
--   The T construction uses the arc Coordinates Case A of adm Arc A of P1free of adm11 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleArcDatumGivesArcPropertyStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleArcDatumGivesArcPropertyStatement.lean#L8-L9

import Mathlib
import Definitions.hex_75.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleArcDatumGivesArcProperty
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_46.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleArcDatumGivesArcPropertyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.arcCoordinatesCaseA_of_admArcA_of_P1free_of_adm11 : ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F), UnusedSlot80.AdmArcA D HW F Cm → DeltaInvariantLattices.WachLatticeFreeGlobal D HW F → RamifiedCoefficientChains.adm11 D → UnusedSlot80.ArcLiftingCoordinates D HW F Cm := by sorry
