-- Prove2me | Theorems.hex_70.hex_fc.Thm_GlobalTheory_TailFix_at_inv
-- name    : GlobalTheory.TailFix.at_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T21:54:23.578279+00:00
-- url     : https://prove2.me/theorems/70fc0ec0-5ce7-56fe-a3c1-ca23c8b64dc4
-- title:
--   Tail Fix: at inv
-- statement:
--   The Tail Fix construction uses the at inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitUnitaryIdempotentTendsto.lean#L49-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitUnitaryIdempotentTendsto.lean#L49-L53

import Mathlib
import Definitions.hex_76.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseAdeleExtInfiniteFinite
import Definitions.hex_b0.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteUnitaryDenseClosureLocal
import Definitions.hex_de.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitUnitaryIdempotentTendsto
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
noncomputable section
open GlobalTheory GlobalTheory.TailFix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}

theorem GlobalTheory.TailFix.at_inv {g : UA σ J} (hg : At (fun u : AF F => u.2) (mat g - 1)) : At (fun u : AF F => u.2) (mat g⁻¹ - 1) := by sorry
