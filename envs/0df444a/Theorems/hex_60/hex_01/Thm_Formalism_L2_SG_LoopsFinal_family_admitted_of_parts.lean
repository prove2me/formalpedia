-- Prove2me | Theorems.hex_60.hex_01.Thm_Formalism_L2_SG_LoopsFinal_family_admitted_of_parts
-- name    : Formalism.L2.SG.LoopsFinal.family_admitted_of_parts
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:26:37.378743+00:00
-- url     : https://prove2.me/theorems/600169eb-1bae-54a1-a9a8-3c23b9e47968
-- title:
--   Loops Final: family admitted of parts
-- statement:
--   The Loops Final construction uses the family admitted of parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LoopsFinal.lean#L40-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LoopsFinal.lean#L40-L45

import Mathlib
import Definitions.hex_f6.hex_5d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LoopTieOfInhab
import Definitions.hex_99.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WRowPinHolds
import Definitions.hex_3c.hex_eb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_SubMemOfIndQ
import Definitions.hex_a5.hex_50.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsFinal
import Definitions.hex_f3.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LocalFormOfHypotheses
import Definitions.hex_60.hex_1c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_BetaLUniq
import Definitions.hex_02.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopsFinal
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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.L2.SG.HidaSetting
  Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2 Formalism.L2.SG.TermTieOf Formalism.L2.SG.LoopTieOf
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LoopsFinal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {eps : ℝ} (Fm : FamP eps) (C1 : ℝ)
variable (At : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, TermTie (Fm.D x i))
  (Yt : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x) (u u' : (Fm.D x i).what₂.Word),
    LoopTie (Fm.D x i) (Fm.L x i) (At x hx i) u u' C1)

theorem Formalism.L2.SG.LoopsFinal.family_admitted_of_parts (h : AdmRec Fm C1) (hV : ∀ Cg cb Cu cT CT C0 A : ℝ, VanishingOnXAndXPlus.FamilyTermVolumeSmallCellBound Fm C1 At Yt Cg cb Cu cT CT C0 A) :
    VanishingOnXAndXPlus.AdmF Fm C1 At Yt := by sorry
