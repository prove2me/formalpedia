-- Prove2me | Theorems.hex_7d.hex_18.Thm_GlobalTheory_SplitIdxDec_actL_apply
-- name    : GlobalTheory.SplitIdxDec.actL_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:46:16.138009+00:00
-- url     : https://prove2.me/theorems/7d18c679-77c3-529a-957b-0324b676aa55
-- title:
--   Split Idx Dec: act L apply
-- statement:
--   The Split Idx Dec construction uses the act L apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RelIndexMovedHomLatticeEqProdHalvesSplitPlace.lean#L126-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RelIndexMovedHomLatticeEqProdHalvesSplitPlace.lean#L126-L126

import Mathlib
import Definitions.hex_53.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HalfLat
import Definitions.hex_df.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexMovedHomLatticeEqProdHalvesSplitPlace
import Theorems.hex_26.hex_44.Thm_Formalism_L2_Pj_actL_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.LFun GlobalTheory.AdelicU GlobalTheory.PRep GlobalTheory.FinZeta GlobalTheory.AdelicScalar GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.LiftRows
open Formalism.IndefR.Lev (levG levChi IsBaseFrame)
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt Hecke dosetInd IsCommensurated)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (IsUnitarisable IsIrrSmooth bcParam)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SplitHecke GlobalTheory.LFun.ConjPlace GlobalTheory.AdelicU GlobalTheory.LFun.SplitTie
noncomputable section
open GlobalTheory GlobalTheory.SplitIdxDec
open GlobalTheory.PlaceModel GlobalTheory.FinWeilO
variable {D : D7} {S T : HSp D}

theorem GlobalTheory.SplitIdxDec.actL_apply (g : GA D T) (x : WO S T) : GlobalTheory.SplitIdx.actL S T g x = actO S T 1 g x := by sorry
