-- Prove2me | Theorems.hex_4c.hex_c9.Thm_GlobalTheory_SW_RecSum_phi_eq_sum
-- name    : GlobalTheory.SW.RecSum.phi_eq_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:22:15.89315+00:00
-- url     : https://prove2.me/theorems/4cc9789d-5522-560f-ae16-e275243a664c
-- title:
--   Rec Sum: phi eq sum
-- statement:
--   The Rec Sum construction uses the phi eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/LevelTestFunctionFiniteSumEquivariant.lean#L312-L344
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/LevelTestFunctionFiniteSumEquivariant.lean#L312-L344

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_b3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilActionPreservesThetaAndInnerProduct
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_09.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructurePropertiesStatement
import Definitions.hex_be.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.RecSum
open TensLat
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} {X : Data E r}
variable {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} {D : Level X} {M : ℕ} {Λ : Lt E n} {L : Lt E r}

theorem GlobalTheory.SW.RecSum.phi_eq_sum (idx : Fin g ≃ X.Ψ × Fin r) (hs : IsSympl X bas) (he : Even n) (hn : r ≤ n)
    (hM : (M : 𝓞 E) ∈ D.𝔪) (hΛ : Λ ∈ Vset E n M) (hL : L ∈ D.lats) (v₀ : Lt E r → TF n g)
    (hv : IsVac X bas D.w (tens Λ (D.sh L)) (unitv (projA X bas D.w (tens Λ (D.sh L)) (v₀ L))))
    {ι : Type} [Fintype ι] (f : ι → Matrix (Fin n) (Fin r) E)
    (h1 : ∀ i, f i ∈ tens Λ ((Ideal.span {2} * conjI D.𝔪) • L))
    (h2 : ∀ i j, (∀ k, Cong X D.𝔪 (f i k) (f j k)) → i = j)
    (h3 : ∀ y, D.dat hn y ≠ 0 → ∃ i, ∀ k, Cong X D.𝔪 (y k) (f i k)) :
    D.phi bas hn v₀ L Λ = ∑ i, D.dat hn (f i) • heisG X bas (f i)
      (unitv (projA X bas D.w (tens Λ (D.sh L)) (v₀ L))) := by sorry
