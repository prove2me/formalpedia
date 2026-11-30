-- Prove2me | Theorems.hex_cb.hex_09.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatA_localLattice_form_integral
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA.localLattice_form_integral
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:10:26.669813+00:00
-- url     : https://prove2.me/theorems/cb09b0c6-4702-57f0-832b-0e13ac64dbaa
-- title:
--   Pf Model Lat A: local Lattice form integral
-- statement:
--   The Pf Model Lat A construction uses the local Lattice form integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/ModelLatA.lean#L181-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/ModelLatA.lean#L181-L188

import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_3b.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelLatA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA
open NumberField Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.FD FractionalIdeal
variable {r : ℕ}
variable (hP : FactPrincipalDatum) {D : D7} (G : Matrix (Fin r) (Fin r) D.host.E)
  (Λ : Submodule (𝓞 D.host.E) (Fin r → D.host.E))
  (hF : ∀ y, y ∈ Λ ↔ ∀ z ∈ Λ, D.host.xi0 * herm G y z ∈ Dinv D)
include hP hF

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA.localLattice_form_integral {x y : Fin r → D.host.E} (hx : x ∈ lattice₂ D Λ) (hy : y ∈ lattice₂ D Λ) :
    IsIntegral ℤ (herm G x y) := by sorry
