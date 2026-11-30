-- Prove2me | Theorems.hex_57.hex_3d.Thm_GlobalTheory_T_exists_idempotent_weightZero_section_of_component
-- name    : GlobalTheory.T.exists_idempotent_weightZero_section_of_component
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:33:55.288403+00:00
-- url     : https://prove2.me/theorems/573dc79b-31a2-5c80-926a-242f68f07508
-- title:
--   T: exists idempotent weight Zero section of component
-- statement:
--   The T construction uses the exists idempotent weight Zero section of component property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ExistsIdempotentWeightZeroSectionOfComponentStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ExistsIdempotentWeightZeroSectionOfComponentStatement.lean#L11-L12

import Mathlib
import Definitions.hex_ac.hex_01.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsIdempotentWeightZeroSectionOfComponent
import Definitions.hex_c6.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_Reframe
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_54.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsIdempotentWeightZeroSectionOfComponentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_idempotent_weightZero_section_of_component : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), EvLaws Xo c → ∀ h : GenFrEx Xo c, Atlas h → ∀ Z : Comp Xo c, ∃ χ ∈ sec Xo c 0 0, χ * χ = χ ∧ evC h Z χ = 1 ∧ ∀ Z', Z' ≠ Z → evC h Z' χ = 0 := by sorry
