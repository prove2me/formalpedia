-- Prove2me | Theorems.hex_a1.hex_ed.Thm_GlobalTheory_T_split_unitary_idempotent_tendsto
-- name    : GlobalTheory.T.split_unitary_idempotent_tendsto
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T22:19:27.142509+00:00
-- url     : https://prove2.me/theorems/a1ed7f65-03ba-58b9-ac0f-733bc9f10ddb
-- title:
--   T: split unitary idempotent tendsto
-- statement:
--   The T construction uses the split unitary idempotent tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitUnitaryIdempotentTendstoStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitUnitaryIdempotentTendstoStatement.lean#L11-L12

import Mathlib
import Definitions.hex_de.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitUnitaryIdempotentTendsto
import Mathlib
import Definitions.hex_76.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseAdeleExtInfiniteFinite
import Definitions.hex_60.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitUnitaryIdempotentTendstoStatement
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem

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

theorem GlobalTheory.T.split_unitary_idempotent_tendsto : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (g : UA σ J), At (fun u : AF F => u.2) (mat g - 1) → Filter.Tendsto (fun S : Finset (Pl F) => GlobalTheory.TailFix.splU (GlobalTheory.TailFix.idem S) (GlobalTheory.TailFix.idem_mul_self S) g) Filter.atTop (𝓝 g) := by sorry
