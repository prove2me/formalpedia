-- Prove2me | Theorems.hex_52.hex_8c.Thm_P2M_GlobalTheory_HighWtEmb_NabInter___X_ne_3c59722bacea
-- name    : P2M_GlobalTheory_HighWtEmb_NabInter___X_ne_3c59722bacea
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T13:12:47.188746+00:00
-- url     : https://prove2.me/theorems/528cb1fe-e4c3-559d-83c2-372ef2d257de
-- title:
--   P2 M Global Theory High Wt Emb Nab Inter   X ne 3c59722bacea: P2 M Global Theory High Wt Emb Nab Inter   X ne 3c59722bacea
-- statement:
--   The P2 M Global Theory High Wt Emb Nab Inter   X ne 3c59722bacea construction uses the P2 M Global Theory High Wt Emb Nab Inter   X ne 3c59722bacea property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemDualWeylProductSpanOfFactorwiseDualWeyl.lean#L167-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemDualWeylProductSpanOfFactorwiseDualWeyl.lean#L167-L168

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

theorem P2M_GlobalTheory_HighWtEmb_NabInter___X_ne_3c59722bacea (τ : ι) (p : BVar N ι) (h : p.1 ≠ τ) : Ψ (k := k) N τ (X p) = X ⟨p, h⟩ := by sorry

alias «GlobalTheory».«HighWtEmb».«NabInter».«Ψ_X_ne» := P2M_GlobalTheory_HighWtEmb_NabInter___X_ne_3c59722bacea
