-- Prove2me | Theorems.hex_d7.hex_58.Thm_P2M_ReciprocityTheory_ChartRestriction_G_FD_FourierCubeVolume_herm___020bf96602f4
-- name    : P2M_ReciprocityTheory_ChartRestriction_G_FD_FourierCubeVolume_herm___020bf96602f4
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T15:24:13.343243+00:00
-- url     : https://prove2.me/theorems/d75883b0-1b4d-46e4-a170-2d140b44ed5f
-- title:
--   P2 M Reciprocity Theory Chart Restriction G FD Fourier Cube Volume herm   020bf96602f4: P2 M Reciprocity Theory Chart Restriction G FD Fourier Cube Volume herm   020bf96602f4
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction G FD Fourier Cube Volume herm   020bf96602f4 construction uses the P2 M Reciprocity Theory Chart Restriction G FD Fourier Cube Volume herm   020bf96602f4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/FundamentalDomains/FourierCubeVolume.lean#L109-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/FundamentalDomains/FourierCubeVolume.lean#L109-L109

import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_45.hex_82.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FixedPointImaginarySpan
import Definitions.hex_9f.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ContinuousRl
import Definitions.hex_ee.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCubeVolume
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FD.FourierCubeVolume
open NumberField Complex ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FD.FourierCoefficientMatrices MeasureTheory Set Filter
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
  (u : Fin 2 → Fin r → E) (g : ℕ) (ω : Fin (4 * Fintype.card X.Ψ) → X.Ψ → Fin 2 → Fin 2 → ℂ)
  (G : Frame X.Ψ r → ℂ)
variable {X u g ω G}
variable (hω : X.IsLZBasis g ω)
  (hadd : ∀ b b' x, X.Zb u b (X.Zb u b' x) = X.Zb u (b + b') x)
  (hdomH : ∀ b, IsHermFam b → ∀ x ∈ X.dom, X.Zb u b x ∈ X.dom)
include hω

theorem P2M_ReciprocityTheory_ChartRestriction_G_FD_FourierCubeVolume_herm___020bf96602f4 (j : Fin (4 * Fintype.card X.Ψ)) : IsHermFam (ω j) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«G».«FD».«FourierCubeVolume».«herm_ω» := P2M_ReciprocityTheory_ChartRestriction_G_FD_FourierCubeVolume_herm___020bf96602f4
