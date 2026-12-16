-- Prove2me | Theorems.hex_51.hex_cc.Thm_GlobalTheory_Mem_KerForm_sharp_evC
-- name    : GlobalTheory.Mem.KerForm.sharp_evC
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:58:49.20567+00:00
-- url     : https://prove2.me/theorems/51cc86da-5b96-52fd-920e-083a1460d32a
-- title:
--   Ker Form: sharp ev C
-- statement:
--   The Ker Form construction uses the sharp ev C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/KernelFormComplexPolynomialIdentity.lean#L26-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/KernelFormComplexPolynomialIdentity.lean#L26-L40

import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_f5.hex_74.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_DiagramFitsSourceRank
import Definitions.hex_02.hex_4c.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_ThetaIsometryFactsHold
import Definitions.hex_59.hex_62.Def_Formalism_LocalRingCardinality_FactDelDualNabla
import Definitions.hex_e0.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DominantWeightPolynomialFunctionalMinorsStatement
import Definitions.hex_68.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelFormComplexPolynomialIdentity
import Theorems.hex_ba.hex_f1.Thm_Formalism_BasicNotions_DGamMink_chTw
import Theorems.hex_f0.hex_1d.Thm_Formalism_BranchingDeterminantCap_VacLev_sharp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.KerForm
open Classical

theorem GlobalTheory.Mem.KerForm.sharp_evC (D : D7) (O : ∀ u μ, GL3Theta.LiftObj D (D.chTw u μ)) (u : D.what₂.Word) (μ : D.what₂.Tup) (i : ℕ) (hi : i < D.R.m)
    (v : ValQ O u μ i) :
    (D.chTw u μ).sharp i (evC O u μ i v) = frPoly (O u μ) i
      (MvPolynomial.map D.what₂.embLL (srcPol u μ i (secC O u μ i v : MvPolynomial (GL3Theta.FrV D (D.R.N i)) D.what₂.LL))) := by sorry
