-- Prove2me | Theorems.hex_d5.hex_e2.Thm_GlobalTheory_SiegelTheta_ht_bdd
-- name    : GlobalTheory.SiegelTheta.ht_bdd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:53:01.445039+00:00
-- url     : https://prove2.me/theorems/d5e2dd5f-1291-5f72-9536-de92e0f7689c
-- title:
--   Siegel Theta: ht bdd
-- statement:
--   The Siegel Theta construction uses the ht bdd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelSetWittFrameDomain.lean#L24-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelSetWittFrameDomain.lean#L24-L30

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_01.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformSchwartzSeminormBoundStatement
import Definitions.hex_f5.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelContinuousFunctionalStatement
import Definitions.hex_ba.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelSetWittFrameSchwartzBoundStatement
import Definitions.hex_6c.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelSetWittFrameDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
open GlobalTheory GlobalTheory.SiegelTheta

theorem GlobalTheory.SiegelTheta.ht_bdd {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
    (J : Matrix (Fin n) (Fin n) E) {C₀ K : Set (GAd σ J)} (hC₀ : IsCompact C₀) (hK : IsCompact K) :
    ∃ B : ℝ, ∀ x ∈ C₀, ∀ k ∈ K, (heightGL F (HA.mat (AF F) σ J (x * k)) : ℝ) ≤ B := by sorry
