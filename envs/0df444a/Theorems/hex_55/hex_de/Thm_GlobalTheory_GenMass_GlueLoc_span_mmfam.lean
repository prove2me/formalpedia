-- Prove2me | Theorems.hex_55.hex_de.Thm_GlobalTheory_GenMass_GlueLoc_span_mmfam
-- name    : GlobalTheory.GenMass.GlueLoc.span_mmfam
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T10:33:58.909112+00:00
-- url     : https://prove2.me/theorems/55de6207-85a3-599a-b90e-fca7cfc38382
-- title:
--   Glue Loc: span mmfam
-- statement:
--   The Glue Loc construction uses the span mmfam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GluedUnimodularLatticeIffLocalCompletions.lean#L93-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GluedUnimodularLatticeIffLocalCompletions.lean#L93-L97

import Mathlib
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_d7.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_InVolumesAtOfSWS
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobSet
import Definitions.hex_66.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DensFrame
import Definitions.hex_73.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GluedUnimodularLatticeIffLocalCompletions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.TermLoc Formalism.L2.SG.RowsConc Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.FourierDecayAlt GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GenMass GlobalTheory.GenMass.GlueLoc
open Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt
variable {D : D7} (Z : LocDat D)
variable (FP : ∀ p : PlF D, LocNG.FPair (locH Z p) D.R.rS) {T T' : D.host.E}
  (G : LFlag (VS D) D.R.rS T) (G' : LFlag (VS D) D.R.rS T')

theorem GlobalTheory.GenMass.GlueLoc.span_mmfam (p : PlF D) (Λ : Submodule (Z.M p).L.O (Vp D p)) :
    Submodule.span (Z.M p).L.O (Set.range ((locH Z p).MMfam (tm FP G G' p Λ))) =
      lattice₂ D Z.M p (MMof D G.fl G') := by sorry
