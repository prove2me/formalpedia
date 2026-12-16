-- Prove2me | Theorems.hex_8d.hex_bd.Thm_GlobalTheory_PenLoc_transfer
-- name    : GlobalTheory.PenLoc.transfer
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:37:51.189634+00:00
-- url     : https://prove2.me/theorems/8dbda0bf-30a9-5ce9-9531-0194e7883722
-- title:
--   Pen Loc: transfer
-- statement:
--   The Pen Loc construction uses the transfer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TrueGeometryTupleFreeValue.lean#L108-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TrueGeometryTupleFreeValue.lean#L108-L121

import Mathlib
import Definitions.hex_45.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StepBeforeLastEqSSucc
import Definitions.hex_4e.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TupleFreeLevelLeCompact
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_68.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnKernelDataCompatibleStepCharts
import Definitions.hex_d0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdAtKStdOfTwist
import Definitions.hex_4e.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwistPrimeRationalCosetSameOrbitIffLevel
import Definitions.hex_07.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFiniteAdeleProjectionIntegralReduction
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceProjectionEqOfPrimeComponentEq
import Definitions.hex_34.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousSwapR
import Definitions.hex_51.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryTwistLocalData
import Definitions.hex_bf.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BcPrVMemLevelVLOfMoves
import Definitions.hex_38.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryTupleFreeValue
import Theorems.hex_d1.hex_c8.Thm_Formalism_FourierDecayAlt_P_BranchingSystems_Sys_box
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_ff.hex_dc.Thm_Formalism_HN_Rerealization_transfer
import Theorems.hex_32.hex_38.Thm_Formalism_IrreducibleCountingLemmas_GaloisIrreducibility_GTAlt_transfer
import Theorems.hex_96.hex_9c.Thm_Formalism_MainNotions_IntegralHeckeForms_Idx_transfer
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_87.hex_2d.Thm_Formalism_SLP_P_transfer
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_9b.hex_1b.Thm_GlobalTheory_Orb_IsFinFamily_transfer
import Theorems.hex_d0.hex_b5.Thm_GlobalTheory_SecRingIso_PresMul_transfer
import Theorems.hex_c4.hex_08.Thm_GlobalTheory_Segre_Embeds_box

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.TwBridge
open GlobalTheory.SymBridge (toLoc IsOrd yPos xPos IsCompl)
open GlobalTheory.PenVol GlobalTheory.TwBridge.Lev GlobalTheory.TwBridge.LevOrb
open scoped TensorProduct
open GlobalTheory GlobalTheory.PenLoc
variable {F E k : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}

theorem GlobalTheory.PenLoc.transfer {A : Type} [Fintype A] [DecidableEq A] {J : Subgroup (GL (A ⊕ Fin 0) k)} (h1 : KOne k _ ≤ J) (hJ : J ≤ KO k _)
    {P : HeightOneSpectrum (𝓞 E)} (π : E ⊗[F] FiniteAdeleRing (𝓞 F) F →+* k) (hπ : ∀ z, IntAtA (F := F) P z → π z ∈ 𝒪[k]) {ϖ : kˣ}
    (hϖ : π (iA F E ((qOf P : ℕ) : E)) = ϖ) (hϖ1 : valuation k (ϖ : k) < 1) (e : A ⊕ Fin 0 ≃ Fin n) {M D : ℕ} (hD : 1 ≤ D)
    (hM : 2 * M ≤ D) {y : A → k} (hy : y ∈ box A (ϖ ^ M)⁻¹) {K f κ r : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)}
    (hK : locG π e K ∈ J) (hf : GlobalTheory.TwU.CongAt P D (K⁻¹ * f)) (hr : GlobalTheory.TwU.CongAt P D ((f⁻¹ * κ * f)⁻¹ * r)) :
    locG π e r ∈ cosStab J (box A (ϖ ^ M)) (Submodule.Quotient.mk y) ↔
      locG π e κ ∈ cosStab J (box A (ϖ ^ M)) (Submodule.Quotient.mk ((locG π e K).val.toBlocks₁₁ *ᵥ y)) := by sorry
