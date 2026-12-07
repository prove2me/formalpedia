-- Prove2me | Theorems.hex_81.hex_c0.Thm_GlobalTheory_T_config_a_local_measure_preserving
-- name    : GlobalTheory.T.config_a_local_measure_preserving
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:03:27.985036+00:00
-- url     : https://prove2.me/theorems/81c0e337-0cb7-5e98-859d-60a5f31a3604
-- title:
--   T: config a local measure preserving
-- statement:
--   The T construction uses the config a local measure preserving property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigALocalMeasurePreserving.lean#L415-L505
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigALocalMeasurePreserving.lean#L415-L505

import Mathlib
import Definitions.hex_5e.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabAtPair
import Definitions.hex_fe.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousMatPair
import Definitions.hex_3a.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalMeasurePreserving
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open GlobalTheory.ThK.LemF.QuotInv GlobalTheory.ThK.LemF.QuotInv.StabCoord
noncomputable section
set_option maxHeartbeats 4000000

theorem GlobalTheory.T.config_a_local_measure_preserving : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ)
    (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' → ∀ (hσ : ∀ e, σ (σ e) = e) (v : Pl F),
    ∃ Φ : stabAtPair σ G.V (evFin F v) H.x H.y × (vecAt F E b (evFin F v) × skewAt σ (evFin F v)) ≃ₜ
        stabAt σ G.V (evFin F v) H.x,
      (∀ q', ∃ (l' : stabAtPair σ G.V (evFin F v) H.x H.y)
        (f : stabAtPair σ G.V (evFin F v) H.x H.y → vecAt F E b (evFin F v))
        (g : stabAtPair σ G.V (evFin F v) H.x H.y × vecAt F E b (evFin F v) → skewAt σ (evFin F v)),
        Continuous f ∧ Continuous g ∧ ∀ l a c, Φ (l, (a, c)) * q' = Φ (l * l', (a + f l, c + g (l, a)))) ∧
      ∀ (t : (AE F E)ˣ) (m : UA σ G.V.J), IsLevi H t (1 : UA σ G₁.V.J) m → ∀ l a c,
        ((Φ (l, (vecAtSmul (cA σ (t⁻¹ : (AE F E)ˣ).1) a, normSmul hσ (t⁻¹ : (AE F E)ˣ).1 c))).1.1 : UA σ G.V.J) =
          m⁻¹ * (Φ (l, (a, c))).1.1 * m := by sorry
