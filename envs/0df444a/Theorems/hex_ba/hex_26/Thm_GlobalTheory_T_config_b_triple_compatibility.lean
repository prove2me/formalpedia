-- Prove2me | Theorems.hex_ba.hex_26.Thm_GlobalTheory_T_config_b_triple_compatibility
-- name    : GlobalTheory.T.config_b_triple_compatibility
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T17:18:04.729608+00:00
-- url     : https://prove2.me/theorems/ba26cca5-7eb5-5149-947d-ef75288f51ac
-- title:
--   T: config b triple compatibility
-- statement:
--   The T construction uses the config b triple compatibility property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBTripleCompatibilityStatement.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBTripleCompatibilityStatement.lean#L11-L15

import Mathlib
import Definitions.hex_09.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBTripleCompatibility
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_b3.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBTripleCompatibilityStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.config_b_triple_compatibility : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a b : ℕ) (G : Geo σ a (b + 2)) (G₁ : Geo σ a b)
    (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)) (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W)
    (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W), CfgB B G G₁ H H' → IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' → G.p = 0 →
    ∀ e, IsEv B G.M G₁.M 1 H'.ι (iso0 a H') e → ∀ Φ ∈ PolData B G.M, G.M.I om Φ = 0 → G₁.M.I om₁ (e Φ) = 0 := by sorry
