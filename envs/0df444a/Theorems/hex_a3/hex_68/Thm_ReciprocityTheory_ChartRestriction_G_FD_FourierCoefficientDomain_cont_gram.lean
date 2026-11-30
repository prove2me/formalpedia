-- Prove2me | Theorems.hex_a3.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_FD_FourierCoefficientDomain_cont_gram
-- name    : ReciprocityTheory.ChartRestriction.G.FD.FourierCoefficientDomain.cont_gram
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T13:22:37.623816+00:00
-- url     : https://prove2.me/theorems/a3682494-6c38-4765-ade1-6404f98c51a6
-- title:
--   Fourier Coefficient Domain: cont gram
-- statement:
--   The Fourier Coefficient Domain construction uses the cont gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/FundamentalDomains/FourierCoefficientDomain.lean#L99-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/FundamentalDomains/FourierCoefficientDomain.lean#L99-L102

import Definitions.hex_46.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientMatrices
import Definitions.hex_81.hex_62.Def_Lemmata_GeneralBFactBisForm_Imports
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FD.FourierCoefficientDomain
open NumberField Complex ReciprocityTheory.ChartRestriction.G.FD MeasureTheory Metric Set Filter
open scoped ComplexConjugate Topology
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
  (u : Fin 2 → Fin r → E)

theorem ReciprocityTheory.ChartRestriction.G.FD.FourierCoefficientDomain.cont_gram (τ : X.Ψ) : Continuous fun x : Frame X.Ψ r => gram τ.1 X.Gm (mat x τ) := by sorry
