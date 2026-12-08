-- Prove2me | Theorems.hex_61.hex_66.Thm_GlobalTheory_DefDoubling_mulVec_mem_latHat_of_fin_one
-- name    : GlobalTheory.DefDoubling.mulVec_mem_latHat_of_fin_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T02:39:13.919065+00:00
-- url     : https://prove2.me/theorems/6166ff6a-6c62-579e-a335-045cd8f3352c
-- title:
--   Def Doubling: mul Vec mem lat Hat of fin one
-- statement:
--   The Def Doubling construction uses the mul Vec mem lat Hat of fin one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulVecMemLatHatOfFinOne.lean#L39-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulVecMemLatHatOfFinOne.lean#L39-L57

import Mathlib
import Definitions.hex_a0.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsRationalDblCoord_fc0d7e7d8715338f
import Definitions.hex_92.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTopologicalRingAdeleE
import Definitions.hex_47.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteClassSetHermitianUnitaryOpenLevel
import Definitions.hex_c2.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassBotBotOfInfinite
import Definitions.hex_f7.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajorantStabilizerIwasawaLine
import Definitions.hex_24.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfSig
import Definitions.hex_80.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactLevelOffFinEmpty
import Definitions.hex_ac.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteCompactArchimedeanMaximal
import Definitions.hex_94.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenStabOfDefinite
import Definitions.hex_7d.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulVecMemLatHatOfFinOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.Eis GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cont
open GlobalTheory GlobalTheory.DefDoubling
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.DefDoubling.mulVec_mem_latHat_of_fin_one {σ : E →ₐ[F] E} {n : ℕ} (X : Spc F E n)
    {π : HA (AF F) σ X.Jᵀ →* HA (Af F) σ X.Jᵀ} (hπ : GlobalTheory.Mass.IsFinProj σ X.Jᵀ π) {g : GAd σ X.Jᵀ} (hg : π g = 1)
    {z : Fin n → AE F E} (hz : z ∈ latHat X) : (matHom (AF F) σ X.Jᵀ g).1 *ᵥ z ∈ latHat X := by sorry
