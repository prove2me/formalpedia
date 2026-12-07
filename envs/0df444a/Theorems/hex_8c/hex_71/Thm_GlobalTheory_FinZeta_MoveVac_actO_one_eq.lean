-- Prove2me | Theorems.hex_8c.hex_71.Thm_GlobalTheory_FinZeta_MoveVac_actO_one_eq
-- name    : GlobalTheory.FinZeta.MoveVac.actO_one_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:36:45.132574+00:00
-- url     : https://prove2.me/theorems/8c71fbae-0210-58a5-bae7-c98361dadd77
-- title:
--   Move Vac: act O one eq
-- statement:
--   The Move Vac construction uses the act O one eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilOperatorKeepsLatticeVacuumOfTrivialAt.lean#L22-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilOperatorKeepsLatticeVacuumOfTrivialAt.lean#L22-L38

import Mathlib
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConstMemBddAut
import Definitions.hex_29.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicUnitaryComponentAtPlaceLaws
import Definitions.hex_8b.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CmAdeleIdempotentOfPlaceProperties
import Definitions.hex_7c.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilOperatorFixesLatticeVacuumNonsplitUnramified
import Definitions.hex_d6.hex_44.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilOperatorKeepsLatticeVacuumOfTrivialAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.LFun GlobalTheory.AdelicU GlobalTheory.PRep GlobalTheory.FinZeta GlobalTheory.AdelicScalar GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.LiftRows
open Formalism.IndefR.Lev (levG levChi IsBaseFrame)
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt Hecke dosetInd IsCommensurated)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (IsUnitarisable IsIrrSmooth bcParam)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinZeta GlobalTheory.FinZeta.MoveVac

theorem GlobalTheory.FinZeta.MoveVac.actO_one_eq {D : D7} {S T : HSp D} {v : HeightOneSpectrum (𝓞 D.host.F)} {g : GA D T}
    (hg : projV T v g = 1) {u : WO S T} (hu : u ∈ latO S T (frameLat S) (frameLat T) fun w => w = v) :
    actO S T 1 g u = u := by sorry
