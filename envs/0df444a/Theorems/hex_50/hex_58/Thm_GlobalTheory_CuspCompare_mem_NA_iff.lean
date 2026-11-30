-- Prove2me | Theorems.hex_50.hex_58.Thm_GlobalTheory_CuspCompare_mem_NA_iff
-- name    : GlobalTheory.CuspCompare.mem_NA_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:25:17.205312+00:00
-- url     : https://prove2.me/theorems/50588145-4281-5bbe-b09e-306c7a1dc652
-- title:
--   Cusp Compare: mem NA iff
-- statement:
--   The Cusp Compare construction uses the mem NA iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AdelicTransportMeasureFirst.lean#L387-L428
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AdelicTransportMeasureFirst.lean#L387-L428

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_a6.hex_27.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_TopfBasis
import Definitions.hex_b8.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsCuspHom
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_ee.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnipotentQuotientInvariantProbability
import Definitions.hex_8b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryGroupModelsEquiv
import Definitions.hex_3e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicTransportMeasureFirst
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_74.hex_10.Thm_GlobalTheory_UnipApprox_mem_NA_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CuspCompare
open MeasureTheory Matrix
open Formalism.MainNotions.S Formalism.UG NumberField
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes (HA AF Ainf inclR fstA sndA)

theorem GlobalTheory.CuspCompare.mem_NA_iff (I : AutInst) (θ : InfinitePlace I.F → (Ainf I.F ⊗[I.F] I.E →+* ℂ))
    (hθ : ∀ v, Formalism.MainNotions.StandardLattice.IsInfEmb (I.φ v) (θ v)) (h : HA (AF I.F) I.cm.sig I.J) (x : I.GA)
    (hf : I.fmat x.2 = (Formalism.MainNotions.StandardLattice.finMat I.cm.sig I.J h).map (Algebra.TensorProduct.comm I.F _ _))
    (hi : ∀ v, I.P v * uMat (x.1 v) * (I.P v)⁻¹ = Formalism.MainNotions.StandardLattice.infMat I.cm.sig I.J (θ v) h)
    {r : ℕ} {C R : Matrix (Fin I.n) (Fin r) I.E} {L : Matrix (Fin r) (Fin I.n) I.E}
    (hL : L * C = 1) (hR : cT (starRingEnd I.E) C * I.J * R = 1) :
    x ∈ I.NA (Submodule.span I.E (Set.range C.col)) ↔
      UnipEq (inclR (F := I.F) (AF I.F)) C R (cT (starRingEnd I.E) C * I.J) L ((HA.mat _ _ _ h).1 - 1) := by sorry
