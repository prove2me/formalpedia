-- Prove2me | Theorems.hex_7c.hex_bf.Thm_GlobalTheory_HighWtEmb_exists_prod_functional
-- name    : GlobalTheory.HighWtEmb.exists_prod_functional
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T13:38:31.073726+00:00
-- url     : https://prove2.me/theorems/7cbfd5c8-a644-58cc-b252-25c77dc42574
-- title:
--   High Wt Emb: exists prod functional
-- statement:
--   The High Wt Emb construction uses the exists prod functional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSmulTopOfDualWeylTensorReductionEqZero.lean#L61-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSmulTopOfDualWeylTensorReductionEqZero.lean#L61-L91

import Mathlib
import Definitions.hex_75.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockSub
import Definitions.hex_0f.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDualWeylWeightProjector
import Definitions.hex_2a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalDegreeLeOfColW
import Definitions.hex_da.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSmulTopOfDualWeylTensorReductionEqZero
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
open GlobalTheory GlobalTheory.HighWtEmb

theorem GlobalTheory.HighWtEmb.exists_prod_functional : ∀ (k : Type) [CommRing k] (ι : Type) [Fintype ι] [DecidableEq ι] (σ : Type)
    (φ : ι → (MvPolynomial σ k →ₗ[k] k)), ∃ Φ : MvPolynomial (ι × σ) k →ₗ[k] k,
      ∀ f : ι → MvPolynomial σ k, Φ (∏ τ, rename (fun s : σ => ((τ, s) : ι × σ)) (f τ)) = ∏ τ, φ τ (f τ) := by sorry
