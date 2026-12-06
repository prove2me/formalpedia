-- Prove2me | Theorems.hex_ac.hex_6e.Thm_GlobalTheory_SkewPlaneIdeal_col_prim
-- name    : GlobalTheory.SkewPlaneIdeal.col_prim
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T19:05:02.563284+00:00
-- url     : https://prove2.me/theorems/ac6e2a10-2389-5ef8-9e69-787efaa26fb2
-- title:
--   Skew Plane Ideal: col prim
-- statement:
--   The Skew Plane Ideal construction uses the col prim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneSkewIdealCoprime.lean#L112-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneSkewIdealCoprime.lean#L112-L125

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_b3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationLeOneOfIntegralTraceStatement
import Definitions.hex_09.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitDenominatorIntegralStatement
import Definitions.hex_d9.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSkewIdealCoprime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SkewPlaneIdeal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.SkewPlaneIdeal.col_prim {v : HeightOneSpectrum (𝓞 F)} {τ : E →ₐ[F] Fv F v} {n : ℕ} {L : Submodule (𝓞 E) (Fin n → E)}
    {β : GL (Fin n) (Fv F v)} (hβ : IsSplitBasis τ L β) (j : Fin n) (z : Fin n → E) (hz : ∀ r, β.1 r j = τ (z r)) :
    (fun r => τ (z r)) ∈ splitLat τ L ∧ ∀ t : Fv F v, (fun r => t * τ (z r)) ∈ splitLat τ L → Valued.v t ≤ 1 := by sorry
