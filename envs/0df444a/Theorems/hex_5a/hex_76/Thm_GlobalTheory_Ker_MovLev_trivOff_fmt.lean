-- Prove2me | Theorems.hex_5a.hex_76.Thm_GlobalTheory_Ker_MovLev_trivOff_fmt
-- name    : GlobalTheory.Ker.MovLev.trivOff_fmt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:17:36.521047+00:00
-- url     : https://prove2.me/theorems/5a76d2af-153f-5fc1-bae0-b4ddce395ef6
-- title:
--   Mov Lev: triv Off fmt
-- statement:
--   The Mov Lev construction uses the triv Off fmt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/SelfDualLatticesAtLevel.lean#L252-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/SelfDualLatticesAtLevel.lean#L252-L258

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_ef.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeSelfDualTraceForm
import Definitions.hex_4c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLatticeRationalVectorsInAdelicTranslate
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalUnitaryGroupStructure
import Definitions.hex_71.hex_78.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FiniteAdelicLatticeTransportLaws
import Definitions.hex_f2.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCommonSmulMem
import Definitions.hex_da.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SelfDualLatticesAtLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.MovLev
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Member (cF)
open GlobalTheory.AdLat (hermA sg latOf)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {k : ℕ}

theorem GlobalTheory.Ker.MovLev.trivOff_fmt {V : HSp D} {I : Ideal (𝓞 D.host.F)} {g : GA D V} (h : TrivOff V I g) (u) :
    lf (1 - idem I) • (fmt V g *ᵥ u) = lf (1 - idem I) • u := by sorry
