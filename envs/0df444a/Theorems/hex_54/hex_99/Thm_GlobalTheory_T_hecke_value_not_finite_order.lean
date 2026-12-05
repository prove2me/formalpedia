-- Prove2me | Theorems.hex_54.hex_99.Thm_GlobalTheory_T_hecke_value_not_finite_order
-- name    : GlobalTheory.T.hecke_value_not_finite_order
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:36:08.725908+00:00
-- url     : https://prove2.me/theorems/5499c123-2ff0-5bfa-ba54-ea1696c2cdde
-- title:
--   T: hecke value not finite order
-- statement:
--   The T construction uses the hecke value not finite order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeValueNotFiniteOrderStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeValueNotFiniteOrderStatement.lean#L7-L8

import Mathlib
import Definitions.hex_44.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeValueNotFiniteOrder
import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_a8.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeValueNotFiniteOrderStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hecke_value_not_finite_order : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → IsGalois ℚ E → ∀ (τ : ∀ w : InfinitePlace F, EmbOver E w) (H : Formalism.L2.Host.HChar E) (n : InfinitePlace F → ℤ), H.HasInf (fun w => (τ w).1) n → (∀ w, n w ≠ 0) → ∀ (p : ℕ), p.Prime → ∀ W : HeightOneSpectrum (𝓞 E), Ideal.absNorm W.asIdeal = p → (p : 𝓞 E) ∉ W.asIdeal ^ 2 → ¬ IsOfFinOrder (H.val W) := by sorry
