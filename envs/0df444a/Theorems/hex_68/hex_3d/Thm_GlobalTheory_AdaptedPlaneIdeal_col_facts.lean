-- Prove2me | Theorems.hex_68.hex_3d.Thm_GlobalTheory_AdaptedPlaneIdeal_col_facts
-- name    : GlobalTheory.AdaptedPlaneIdeal.col_facts
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:45:53.287251+00:00
-- url     : https://prove2.me/theorems/683d4aea-ca64-58fa-9d3a-b9804e283663
-- title:
--   Adapted Plane Ideal: col facts
-- statement:
--   The Adapted Plane Ideal construction uses the col facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneHermitianIdealCoprime.lean#L155-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneHermitianIdealCoprime.lean#L155-L168

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_28.hex_99.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_HCFFromRecipA
import Definitions.hex_0a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneHermitianIdealCoprime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors Matrix TensorProduct
open GlobalTheory GlobalTheory.AdaptedPlaneIdeal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {v : HeightOneSpectrum (𝓞 F)} {n : ℕ} {L : Submodule (𝓞 E) (Fin n → E)}

theorem GlobalTheory.AdaptedPlaneIdeal.col_facts (τ : E →ₐ[F] Fv F v) {β : GL (Fin n) (Fv F v)} (hβ : IsSplitBasis τ L β) (j : Fin n)
    {x₀ : Fin n → E} (hcol : ∀ r, β.1 r j = τ (x₀ r)) :
    (fun r => τ (x₀ r)) ∈ splitLat τ L ∧
      ∀ c : Fv F v, (c • fun r => τ (x₀ r)) ∈ splitLat τ L → c ∈ v.adicCompletionIntegers F := by sorry
