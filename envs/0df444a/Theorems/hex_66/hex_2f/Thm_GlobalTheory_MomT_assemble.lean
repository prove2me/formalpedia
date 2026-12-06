-- Prove2me | Theorems.hex_66.hex_2f.Thm_GlobalTheory_MomT_assemble
-- name    : GlobalTheory.MomT.assemble
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T04:18:41.205889+00:00
-- url     : https://prove2.me/theorems/662fc61b-326e-540a-b17a-afbe2b070763
-- title:
--   Mom T: assemble
-- statement:
--   The Mom T construction uses the assemble property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MemSuppBarOfNe.lean#L84-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MemSuppBarOfNe.lean#L84-L137

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_0d.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AbsNormEqOfSplit
import Definitions.hex_bb.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotDvdDifferent
import Definitions.hex_32.hex_ef.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallFacts
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_a0.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormPadicEmbeddingLeOneOfMemInverseHalfDifferent
import Definitions.hex_f6.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AbsNormSpanInvol
import Definitions.hex_74.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormSubEqOne
import Definitions.hex_ce.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PerLatticeFacts
import Definitions.hex_11.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteQuotDivLatMulLatHomAt
import Definitions.hex_39.hex_15.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PeriodLatticeHalfLatticeInclusionsSplitPrime
import Definitions.hex_c5.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AddSubgroupRepsExistenceCardSum
import Definitions.hex_de.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRepsSupOfFiniteQuot
import Definitions.hex_f3.hex_43.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicNumbersPadicPlacesFacts
import Definitions.hex_33.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AbsNormSplitPlace
import Definitions.hex_10.hex_12.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocPAAAndPrimesNe
import Definitions.hex_c5.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RatIntOfIsIntegral
import Definitions.hex_e9.hex_46.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousToZModComp
import Definitions.hex_74.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NegOneZpowRound
import Definitions.hex_58.hex_07.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MomentCompanion
import Definitions.hex_78.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelDetCompanion
import Definitions.hex_bd.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPrimeUnder
import Definitions.hex_65.hex_19.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexPerDvd
import Definitions.hex_ab.hex_91.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ApplyMemLocP
import Definitions.hex_99.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexNeZeroOfSmul
import Definitions.hex_5a.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MomentsCosetSum
import Definitions.hex_b6.hex_10.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemSuppBarOfNe
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.MomT
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable
variable {X : Fields} (A : Amb X) {a b : ℕ} (S : Finset (HeightOneSpectrum (𝓞 X.E)))
  (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b))

theorem GlobalTheory.MomT.assemble {p : ℕ} [Fact p.Prime] (lam : TaylorLogMetric.Qbar →+* ℂ_[p]) (ι : X.K →+* ℂ_[p])
    (hlam : ∀ k, A.σ₀ k ∈ TaylorLogMetric.Qbar ∧ TaylorLogMetric.lamC lam (A.σ₀ k) = ι k) (cA c : ℕ) (hcA : 0 < cA) (hc : 0 < c)
    (hN : IsSdLat N) (hN' : IsSdLat N') (Ξ : HomE X.E a b → X.K)
    (hχ : A.chiF a b N N' ∈ TaylorLogMetric.Qbar) (hχ1 : ‖TaylorLogMetric.lamC lam (A.chiF a b N N')‖ = 1)
    (C : AddSubgroup (HomE X.E a b)) (hC : C ≤ (divLat cA (homAt S N N')).toAddSubgroup) (J : Finset (HomE X.E a b))
    (hJ : IsReps (mulLat c (homAt S N N')).toAddSubgroup C J)
    (h0 : ∀ x ∈ divLat cA (homAt S N N'), ∀ y ∈ mulLat c (homAt S N N'), Ξ (x + y) = Ξ x)
    (h1 : ∀ x ∈ divLat cA (homAt S N N'), ∀ y ∈ C, Ξ (x + y) = Ξ x)
    (h2 : ∀ x ∈ divLat cA (homAt S N N'), ‖ι (Ξ x)‖ ≤ 1)
    (Sup : Set (HomE X.E a b)) (tab : HomE X.E a b → (DVar X.Tau a b →₀ ℕ) → ℂ_[p])
    (h3 : ∀ x ∈ divLat cA (homAt S N N'), Ξ x ≠ 0 → InIntClosure Sup tab Set.univ
      fun m => TaylorLogMetric.lamC lam (∑ j ∈ J, jetC A.cD (A.thInd S N N' c (x + j)) m)) :
    InIntClosure Sup tab (RatIdx A S cA c N N' Ξ) fun m => ι (jetSum A S cA c N N' Ξ m) := by sorry
