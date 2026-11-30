-- Prove2me | Theorems.hex_66.hex_d9.Thm_GlobalTheory_Alc_HighestVec_isWeightedHomogeneous_rename_rows
-- name    : GlobalTheory.Alc.HighestVec.isWeightedHomogeneous_rename_rows
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:13:33.612452+00:00
-- url     : https://prove2.me/theorems/66d95368-a649-5418-854a-d00f7032629f
-- title:
--   Highest Vec: is Weighted Homogeneous rename rows
-- statement:
--   The Highest Vec construction uses the is Weighted Homogeneous rename rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsDominantHighestVectorOfLtStable.lean#L52-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsDominantHighestVectorOfLtStable.lean#L52-L71

import Mathlib
import Definitions.hex_88.hex_09.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodTopBot
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_71.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RowPolarizationOperatorsActionOnRowWeightStatement
import Definitions.hex_31.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsDominantHighestVectorOfLtStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BasicNotions GlobalTheory.Alc
noncomputable section
open GlobalTheory GlobalTheory.Alc GlobalTheory.Alc.HighestVec

theorem GlobalTheory.Alc.HighestVec.isWeightedHomogeneous_rename_rows {k : Type} [Field k] {N : ℕ} (σ : Equiv.Perm (Fin N))
    {v : MvPolynomial (Fin N × Fin N) k} {μ : Fin N → ℕ}
    (hv : IsWeightedHomogeneous (rowW N N) v μ) :
    IsWeightedHomogeneous (rowW N N) (rename (fun x : Fin N × Fin N => (σ x.1, x.2)) v) (μ ∘ σ.symm) := by sorry
