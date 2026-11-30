-- Prove2me | Theorems.hex_49.hex_56.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_residue_coe_d331753d7798
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_residue_coe_d331753d7798
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:34:17.495617+00:00
-- url     : https://prove2.me/theorems/49560f0e-7976-5de2-b5ca-8a4f9ee7681f
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization residue coe d331753d7798: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization residue coe d331753d7798
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization residue coe d331753d7798 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization residue coe d331753d7798 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/MIdealOverOneBlockEq.lean#L54-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/MIdealOverOneBlockEq.lean#L54-L59

import Mathlib
import Definitions.hex_31.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_OneBlockPnPt
import Definitions.hex_d3.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemMIdealOverIff
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Definitions.hex_7f.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPointDegreePos
import Definitions.hex_cf.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MIdealOverOneBlockEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mConeMapOver mIdealOver chartRingOver)
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_residue_coe_d331753d7798 {F : Type} [Field F] {K : Type} {ι : K → Type} {Ω : Type} [Field Ω] [Algebra F Ω]
    {y : (Σ k, ι k) → Ω} {c : ∀ k, ι k} {p : Ideal (chartRingOver F y c)} [p.IsPrime] (a : chartRingOver F y c) :
    IndefiniteRowSideFullHecke.Kleiman2.residue F y c p (a : Ω) =
      algebraMap (chartRingOver F y c ⧸ p) (IndefiniteRowSideFullHecke.Kleiman2.ResField F y c p) (Ideal.Quotient.mk p a) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«residue_coe» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_residue_coe_d331753d7798
