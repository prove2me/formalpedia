-- Prove2me | Theorems.hex_71.hex_2d.Thm_GlobalTheory_LamF_deg_eq_ndeg_of_line
-- name    : GlobalTheory.LamF.deg_eq_ndeg_of_line
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:25:21.448327+00:00
-- url     : https://prove2.me/theorems/712dadec-e0e9-5393-936b-3d873737d5e3
-- title:
--   Lam F: deg eq ndeg of line
-- statement:
--   The Lam F construction uses the deg eq ndeg of line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/DegEqNdegOfLine.lean#L10-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/DegEqNdegOfLine.lean#L10-L19

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_LamLetters
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_41.hex_17.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_TwoMulDegDualLineCmIdeal
import Definitions.hex_c2.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_DegEqNdegOfLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.LamCM
open GlobalTheory GlobalTheory.LamF

theorem GlobalTheory.LamF.deg_eq_ndeg_of_line : ∀ (K : Type) [Field K] [NumberField K] (V : Type) [AddCommGroup V] [Module K V]
    [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (h : HermFam K V) (Λ : Submodule (𝓞 K) V) (v : V) (ℓ : MLine K),
    v ≠ 0 → ℓ.Good → (∀ z, z ∈ Λ ↔ ∃ c ∈ ℓ.I, z = c • v) → (∀ s, ℓ.n s ^ 2 = (h.form s v v).re) →
    deg h Λ = ℓ.ndeg := by sorry
