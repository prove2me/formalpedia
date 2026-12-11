-- Prove2me | Theorems.hex_9d.hex_ff.Thm_GlobalTheory_ColRows_weightTie_of_stdKer
-- name    : GlobalTheory.ColRows.weightTie_of_stdKer
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T15:57:12.378948+00:00
-- url     : https://prove2.me/theorems/9dffa3d7-c570-5de6-a612-23f8f34967fe
-- title:
--   Col Rows: weight Tie of std Ker
-- statement:
--   The Col Rows construction uses the weight Tie of std Ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightCompatibilityStandardKernelDataTrueColumns.lean#L24-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightCompatibilityStandardKernelDataTrueColumns.lean#L24-L44

import Mathlib
import Definitions.hex_8c.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KerSizes
import Definitions.hex_fa.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeightTieTrueCols
import Definitions.hex_81.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnNormParametersEqNatStepGapStatement
import Definitions.hex_36.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RecHeightSWith
import Definitions.hex_81.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsEntC
import Definitions.hex_22.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ColNorm
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_41.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightCompatibilityStandardKernelDataTrueColumns
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ColumnNormCompare (numDatumOfParameters codeRec plRec)
noncomputable section
open GlobalTheory GlobalTheory.ColRows
set_option maxHeartbeats 1000000

theorem GlobalTheory.ColRows.weightTie_of_stdKer : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)), ∀ (L : SizeData₂ (I.rec7 l Z)) (hT : GatTies (I.rec7 l Z)) (Gi : G.Inst (I.rec7 l Z) L) (Gl : G.LatInst (I.rec7 l Z)) (K : G.Consts) (Y : DivX (I.rec7 l Z)) (cX : ExtraC) (ex : Extra (I.rec7 l Z) L hT Gi Gl K Y cX) (t : KerEntTied ex) (W : Formalism.L2.Col.Wts t.X t.Pr.Word (I.rec7 l Z).R) (Del h0 : ℕ), I.StdKer l Z t → HEq W B.wts → (I.rec7 l Z).s.Del = (Del : ℚ) → L.etaSz = ((I.rec7 l Z).R.m : ℝ) * (h0 : ℝ) → ∃ pl : RPl (I.rec7 l Z).R ≃ t.X.Tau, ∀ u, GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds.WeightTie (ofRecord (I.rec7 l Z) L Del h0) W pl (t.word u) (letterOf (I.rec7 l Z) L Del h0 u) := by sorry
