-- Prove2me | Theorems.hex_61.hex_cd.Thm_GlobalTheory_SplitUniq_exists_levi_skew
-- name    : GlobalTheory.SplitUniq.exists_levi_skew
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:05:18.884815+00:00
-- url     : https://prove2.me/theorems/61cd66d8-8649-5b9d-afe8-64b63e0c3611
-- title:
--   Split Uniq: exists levi skew
-- statement:
--   The Split Uniq construction uses the exists levi skew property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitFunctionsAdaptedPlane.lean#L65-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitFunctionsAdaptedPlane.lean#L65-L117

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_f1.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleAdaptedPlaneLocalFactor
import Definitions.hex_03.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentHaarDomainStatement
import Definitions.hex_ed.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitFunctionsAdaptedPlane
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SplitUniq
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open Matrix GlobalTheory.LeviLine

theorem GlobalTheory.SplitUniq.exists_levi_skew {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    {B : Base F E} {n d₁ : ℕ} {W : Spc F E n} {W₁ : Spc F E d₁} {H' : Plane E n d₁} {i₀ i₁ r s : ℕ}
    (hB : B.IsGood σ) (hW : W.IsSkew σ B r s) (hH : H'.IsAdapted σ B W W₁ i₀ i₁) :
    ∃ (t : (AE F E)ˣ) (m : UA σ W.J), IsLevi (W₁ := W₁) H' t 1 m ∧ 1 < (absE F E t : ℝ) := by sorry
