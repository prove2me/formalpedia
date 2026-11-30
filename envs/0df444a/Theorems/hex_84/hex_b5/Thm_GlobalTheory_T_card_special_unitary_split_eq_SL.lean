-- Prove2me | Theorems.hex_84.hex_b5.Thm_GlobalTheory_T_card_special_unitary_split_eq_SL
-- name    : GlobalTheory.T.card_special_unitary_split_eq_SL
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:01:47.296158+00:00
-- url     : https://prove2.me/theorems/84b5b925-412c-57bb-825f-c898ec0e91fa
-- title:
--   T: card special unitary split eq SL
-- statement:
--   The T construction uses the card special unitary split eq SL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardSpecialUnitarySplitEqSLStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardSpecialUnitarySplitEqSLStatement.lean#L8-L9

import Mathlib
import Definitions.hex_56.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardSpecialUnitarySplitEqSL
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_2b.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardSpecialUnitarySplitEqSLStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.card_special_unitary_split_eq_SL : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ), Unr E → ∀ v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)), ¬ (extIdeal (E := E) v).IsPrime → Nat.card (suMat (𝓞 E ⧸ extIdeal v) (resConj v) r) = Nat.card (Matrix.SpecialLinearGroup (Fin r) (𝓞 (maximalRealSubfield E) ⧸ v.asIdeal)) := by sorry
