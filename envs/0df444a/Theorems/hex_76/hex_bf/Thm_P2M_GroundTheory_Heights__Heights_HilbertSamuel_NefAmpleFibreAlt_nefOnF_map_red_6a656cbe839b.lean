-- Prove2me | Theorems.hex_76.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefAmpleFibreAlt_nefOnF_map_red_6a656cbe839b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefAmpleFibreAlt_nefOnF_map_red_6a656cbe839b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:24:55.051911+00:00
-- url     : https://prove2.me/theorems/76bfe77e-1bae-59c0-a483-d7e1e4c25005
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Nef Ample Fibre Alt nef On F map red 6a656cbe839b: P2 M Ground Theory Heights  Heights Hilbert Samuel Nef Ample Fibre Alt nef On F map red 6a656cbe83
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Nef Ample Fibre Alt nef On F map red 6a656cbe839b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Nef Ample Fibre Alt nef On F map red 6a656cbe839b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNefAmpleFibre.lean#L84-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNefAmpleFibre.lean#L84-L125

import Mathlib
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_b5.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefAmpleFibre
import Definitions.hex_54.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKleimanScheme
import Definitions.hex_90.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNefAmpleFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.NefAmpleFibreAlt
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefAmpleFibreAlt_nefOnF_map_red_6a656cbe839b (ℓ : ℕ) [Fact ℓ.Prime] (hGeo : GeoNumStatement ι) {I : IFamily (ZMod ℓ) ι}
    (hI : IsFieldIntersection I) {P : Ideal (MRing ι)} {α : K → ℤ} (hN : NefOnFibres P α) :
    KH.NefOnF I (P.map (red ℓ)) α := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«NefAmpleFibreAlt».«nefOnF_map_red» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefAmpleFibreAlt_nefOnF_map_red_6a656cbe839b
