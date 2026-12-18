-- Prove2me | Theorems.hex_83.hex_d4.Thm_GlobalTheory_ThKAdm_adm
-- name    : GlobalTheory.ThKAdm.adm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:04:07.24297+00:00
-- url     : https://prove2.me/theorems/83d4a897-0166-5782-aff7-e7d0ab2d4959
-- title:
--   Th KAdm: adm
-- statement:
--   The Th KAdm construction uses the adm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleLocalStabiliserInvariance.lean#L61-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleLocalStabiliserInvariance.lean#L61-L228

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_c8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeSocleOverOfSimple
import Definitions.hex_6a.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleArchimedeanComponents
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_16.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactSubgroupUnitaryPointsSupportedAtPlaStatement
import Definitions.hex_20.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilConvergenceOfKernelStatement
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_5d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFundamentalDomainMulRight
import Definitions.hex_db.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralLinearStableRangeStatement
import Definitions.hex_cd.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLeftInvariantThetaStatement
import Definitions.hex_73.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaximalCompactInvariantStatement
import Definitions.hex_01.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDataCompactOrbitFiniteDimStatement
import Definitions.hex_b9.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralElementActsByScalarStatement
import Definitions.hex_17.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimKStableContinuousInvariantStatement
import Definitions.hex_1b.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftLeftInvariant
import Definitions.hex_48.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceTripleStabilizerFixedStatement
import Definitions.hex_6d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleLocalStabiliserInvariance
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_8d.hex_09.Thm_PI_VolStabS_IsAdmS_adm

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
open GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThetaCplV
noncomputable section
open GlobalTheory GlobalTheory.ThKAdm

theorem GlobalTheory.ThKAdm.adm : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Base F E) (a a' : ℕ) (G : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Geo σ a a') (X : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Chars F E) (om : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ G.V G.W) (om' : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ G.V' G.W), GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.IsTriple B G X om om' → ∀ (v : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Pl F) (K : Subgroup (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.UA σ G.W.J)),
    (∀ g ∈ K, g ∈ GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.UAt σ G.W (GlobalTheory.AdelicU.evFin F v)) → IsCompact (K : Set (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.UA σ G.W.J)) →
    (∃ O : Set (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.UA σ G.W.J), IsOpen O ∧ (1 : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.UA σ G.W.J) ∈ O ∧
      ∀ g ∈ O, g ∈ GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.UAt σ G.W (GlobalTheory.AdelicU.evFin F v) → g ∈ K) →
    ∀ Φ ∈ GlobalTheory.ThK.PolData B G.M, ∃ s : Finset (GlobalTheory.ThK.Fn F a (a + a')), (↑s ⊆ (GlobalTheory.ThK.PolData B G.M : Set (GlobalTheory.ThK.Fn F a (a + a')))) ∧
      ∀ Ψ ∈ Submodule.span ℂ (Set.range fun g : GlobalTheory.ThK.UAtSub σ G.W (GlobalTheory.AdelicU.evFin F v) => om (1, g.1) Φ),
        (∀ k ∈ K, om (1, k) Ψ = Ψ) → ∃ Ψ₀ ∈ Submodule.span ℂ (s : Set (GlobalTheory.ThK.Fn F a (a + a'))), G.M.I om (Ψ - Ψ₀) = 0 := by sorry
