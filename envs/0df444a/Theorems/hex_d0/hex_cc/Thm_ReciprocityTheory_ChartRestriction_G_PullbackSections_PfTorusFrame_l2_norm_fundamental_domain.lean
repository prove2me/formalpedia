-- Prove2me | Theorems.hex_d0.hex_cc.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfTorusFrame_l2_norm_fundamental_domain
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.PfTorusFrame.l2_norm_fundamental_domain
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:18:20.261701+00:00
-- url     : https://prove2.me/theorems/d0ccaabd-1aca-5444-86d3-8ccf467d015f
-- title:
--   Pf Torus Frame: l2 norm fundamental domain
-- statement:
--   The Pf Torus Frame construction uses the l2 norm fundamental domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/TorusFrame.lean#L17-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/TorusFrame.lean#L17-L93

import Definitions.hex_bf.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupGenTies
import Definitions.hex_c3.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_SupSec
import Definitions.hex_d9.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_SumSingleEmbeddingExtendLe
import Definitions.hex_19.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_LemmaS
import Definitions.hex_1f.hex_71.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_HfRsmulRight
import Definitions.hex_a2.hex_d3.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatTheta
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_e2.hex_8b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_TorusFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.PfTorusFrame
open NumberField MeasureTheory ReciprocityTheory.ChartRestriction.G.I2 ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.PfTorusFrame.l2_norm_fundamental_domain (T : PT E) (s : (Fin 1 → Vsp T.dim) → ℂ) (hs : s ∈ T.Sec 1 1) {g : ℕ}
    (L : (Fin g → ℂ) ≃ₗ[ℝ] Vsp T.dim) (Λg : AddSubgroup (Fin g → ℂ)) (hΛ : ∀ γ, γ ∈ T.L ↔ L.symm γ ∈ Λg)
    (Fd : Set (Fin g → ℂ)) (hFd : IsAddFundamentalDomain Λg Fd volume) (θ : (Fin g → ℂ) → ℂ)
    (hθ : ∀ z, ‖s (fun _ => L z)‖ = ‖θ z‖) (Hm : Matrix (Fin g) (Fin g) ℂ)
    (hH : ∀ z, (hermForm Hm z z).re = ‖L z‖ ^ 2)
    (hc9 : (∫ z in Fd, ‖θ z‖ ^ 2 * Real.exp (-Real.pi * (hermForm Hm z z).re)) / (volume Fd).toReal = 1) :
    T.l2 1 s = 1 := by sorry
