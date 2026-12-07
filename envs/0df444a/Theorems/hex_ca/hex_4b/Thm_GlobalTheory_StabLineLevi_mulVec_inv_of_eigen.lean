-- Prove2me | Theorems.hex_ca.hex_4b.Thm_GlobalTheory_StabLineLevi_mulVec_inv_of_eigen
-- name    : GlobalTheory.StabLineLevi.mulVec_inv_of_eigen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:46:37.288563+00:00
-- url     : https://prove2.me/theorems/ca4bc375-4474-5c07-ad3f-bee0185caf6c
-- title:
--   Stab Line Levi: mul Vec inv of eigen
-- statement:
--   The Stab Line Levi construction uses the mul Vec inv of eigen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicLeviUnipotentSplit.lean#L147-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicLeviUnipotentSplit.lean#L147-L152

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_c6.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviTorusElementCm
import Definitions.hex_a4.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameDualGram
import Definitions.hex_93.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLevi
import Definitions.hex_fc.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicLeviUnipotentSplit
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.StabLineLevi
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.StabLineLevi.mulVec_inv_of_eigen {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (a : UA σ J) (v : Fin n → AE F E) (s : (AE F E)ˣ)
    (h : mat a *ᵥ v = s.1 • v) : mat a⁻¹ *ᵥ v = (s⁻¹).1 • v := by sorry
