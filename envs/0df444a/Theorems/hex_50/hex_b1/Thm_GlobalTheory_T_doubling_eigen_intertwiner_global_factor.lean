-- Prove2me | Theorems.hex_50.hex_b1.Thm_GlobalTheory_T_doubling_eigen_intertwiner_global_factor
-- name    : GlobalTheory.T.doubling_eigen_intertwiner_global_factor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:32:26.888939+00:00
-- url     : https://prove2.me/theorems/50b114d5-ec3e-596d-a6a1-b0063f7f4117
-- title:
--   T: doubling eigen intertwiner global factor
-- statement:
--   The T construction uses the doubling eigen intertwiner global factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingEigenIntertwinerGlobalFactorStatement.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingEigenIntertwinerGlobalFactorStatement.lean#L13-L17

import Mathlib
import Definitions.hex_1a.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingEigenIntertwinerGlobalFactor
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_db.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingEigenIntertwinerGlobalFactorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.doubling_eigen_intertwiner_global_factor : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a')
    (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' → ∀ e, IsEv B G.M G₁.M H.ι H'.ι (isoA H H') e → ∀ (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W), IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ Φ ∈ PolData B G.M, ∀ h, ∀ n ∈ unip σ G.V H, ∀ g,
      thetaSum F (e (G.M.co.rho B.ψ (shiftA H H' 1) (om (n * g, h) Φ))) = thetaSum F (e (G.M.co.rho B.ψ (shiftA H H' 1) (om (g, h) Φ))) := by sorry
