-- Prove2me | Theorems.hex_b7.hex_05.Thm_GlobalTheory_ThKAdmPrime_admissible_mod_ker
-- name    : GlobalTheory.ThKAdmPrime.admissible_mod_ker
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T05:07:22.657674+00:00
-- url     : https://prove2.me/theorems/b705a3ff-c437-577e-b863-2e087e5da6d6
-- title:
--   Th KAdm Prime: admissible mod ker
-- statement:
--   The Th KAdm Prime construction uses the admissible mod ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedLocalEvalWeil.lean#L27-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedLocalEvalWeil.lean#L27-L159

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_69.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemFinPt
import Definitions.hex_1f.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanLevelSubgroupClosedMul
import Definitions.hex_fd.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopologyStatement
import Definitions.hex_fd.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteTopologyRationalUnitaryStatement
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_00.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOfMemSpanImage
import Definitions.hex_25.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaLocalGlobalStatement
import Definitions.hex_79.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaExistsDataStatement
import Definitions.hex_42.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedThetaDescentNonvanishingStatement
import Definitions.hex_a2.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedThetaDescentRegularStatement
import Definitions.hex_61.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedThetaDescentSmoothStatement
import Definitions.hex_02.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelSubgroupOpenNeighbourhoodStatement
import Definitions.hex_56.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedLocalEvalWeil
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct Topology
noncomputable section
open GlobalTheory GlobalTheory.ThKAdmPrime
open MeasureTheory

theorem GlobalTheory.ThKAdmPrime.admissible_mod_ker : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Base F E) (a a' : ℕ) (G : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Geo σ a a') (X : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Chars F E) (om : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ G.V G.W) (om' : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ G.V' G.W) (R : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.RealMaps F a a') (Rf : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.FinMaps F a a'), GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.IsMatched B G X om om' R Rf → ∀ (v : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Pl F) (K : Subgroup (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.UA σ G.W.J)),
    (∀ g ∈ K, g ∈ GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.UAt σ G.W (GlobalTheory.AdelicU.evFin F v)) → IsCompact (K : Set (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.UA σ G.W.J)) →
    (∃ O : Set (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.UA σ G.W.J), IsOpen O ∧ (1 : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.UA σ G.W.J) ∈ O ∧
      ∀ g ∈ O, g ∈ GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.UAt σ G.W (GlobalTheory.AdelicU.evFin F v) → g ∈ K) →
    ∀ Φ ∈ (GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁), ∃ s : Finset (GlobalTheory.ThK.Fn F a' (a + a')), (↑s ⊆ ((GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁) : Set (GlobalTheory.ThK.Fn F a' (a + a')))) ∧
      ∀ Ψ ∈ Submodule.span ℂ (Set.range fun g : GlobalTheory.ThK.UAtSub σ G.W (GlobalTheory.AdelicU.evFin F v) => om' (1, g.1) Φ),
        (∀ k ∈ K, om' (1, k) Ψ = Ψ) → ∃ Ψ₀ ∈ Submodule.span ℂ (s : Set (GlobalTheory.ThK.Fn F a' (a + a'))), G.M'.I om' (Ψ - Ψ₀) = 0 := by sorry
