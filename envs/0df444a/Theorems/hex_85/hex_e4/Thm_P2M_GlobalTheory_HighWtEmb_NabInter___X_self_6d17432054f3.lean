-- Prove2me | Theorems.hex_85.hex_e4.Thm_P2M_GlobalTheory_HighWtEmb_NabInter___X_self_6d17432054f3
-- name    : P2M_GlobalTheory_HighWtEmb_NabInter___X_self_6d17432054f3
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T13:13:06.875092+00:00
-- url     : https://prove2.me/theorems/85e46e22-60d0-5d9a-a394-ebc44807303d
-- title:
--   P2 M Global Theory High Wt Emb Nab Inter   X self 6d17432054f3: P2 M Global Theory High Wt Emb Nab Inter   X self 6d17432054f3
-- statement:
--   The P2 M Global Theory High Wt Emb Nab Inter   X self 6d17432054f3 construction uses the P2 M Global Theory High Wt Emb Nab Inter   X self 6d17432054f3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemDualWeylProductSpanOfFactorwiseDualWeyl.lean#L164-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemDualWeylProductSpanOfFactorwiseDualWeyl.lean#L164-L165

import Mathlib
import Definitions.hex_75.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockSub
import Definitions.hex_0f.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDualWeylWeightProjector
import Definitions.hex_b1.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDualWeylProductSpanOfFactorwiseDualWeyl
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Pj GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpTie GlobalTheory.ExpFrame Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds Formalism.CohomologicalDescent.LD Formalism.RankGapBounds.FormsTensorLocalization
open MvPolynomial Formalism.GradedWeylDivisibility GlobalTheory.HighWtEmb
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HighWtEmb GlobalTheory.HighWtEmb.NabInter
variable {k : Type} [Field k]
variable (N : ℕ) {ι : Type} [DecidableEq ι]

theorem P2M_GlobalTheory_HighWtEmb_NabInter___X_self_6d17432054f3 (τ : ι) (v : Fin N × Fin N) : Ψ (k := k) N τ (X (τ, v)) = C (X v) := by sorry

alias «GlobalTheory».«HighWtEmb».«NabInter».«Ψ_X_self» := P2M_GlobalTheory_HighWtEmb_NabInter___X_self_6d17432054f3
