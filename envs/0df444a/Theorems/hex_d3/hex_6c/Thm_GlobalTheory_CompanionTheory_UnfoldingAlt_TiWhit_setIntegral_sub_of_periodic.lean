-- Prove2me | Theorems.hex_d3.hex_6c.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_TiWhit_setIntegral_sub_of_periodic
-- name    : GlobalTheory.CompanionTheory.UnfoldingAlt.TiWhit.setIntegral_sub_of_periodic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:09:32.672661+00:00
-- url     : https://prove2.me/theorems/d36cf3de-96d4-5041-bf80-399ce760b7ee
-- title:
--   Ti Whit: set Integral sub of periodic
-- statement:
--   The Ti Whit construction uses the set Integral sub of periodic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerCompTransposeInv.lean#L24-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerCompTransposeInv.lean#L24-L52

import Mathlib
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_47.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerCompTransposeInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open GlobalTheory.CompanionTheory.UnfoldingAlt
open scoped NumberField.AdeleRing ENNReal Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnfoldingAlt GlobalTheory.CompanionTheory.UnfoldingAlt.TiWhit
open GroundTheory.Automorphic.FourierWhittaker

theorem GlobalTheory.CompanionTheory.UnfoldingAlt.TiWhit.setIntegral_sub_of_periodic {ι : Type*} [Fintype ι] (F : (ι → 𝔸[ℚ]) → ℂ)
    (hF : ∀ ξ ∈ vecLattice ℚ ι, ∀ x, F (ξ + x) = F x) (c : ι → 𝔸[ℚ]) :
    ∫ y in vecDomain ℚ ι, F (c - y) ∂vecMeasure ℚ ι = ∫ y in vecDomain ℚ ι, F y ∂vecMeasure ℚ ι := by sorry
