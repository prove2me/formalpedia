-- Prove2me | Theorems.hex_8f.hex_e6.Thm_P2M_GlobalTheory_T_finite_closure_theta_ratios_of_isCl__0e506fa30060
-- name    : P2M_GlobalTheory_T_finite_closure_theta_ratios_of_isCl__0e506fa30060
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:20:04.436422+00:00
-- url     : https://prove2.me/theorems/8fe6d26c-395c-56c4-8c74-a08140687953
-- title:
--   P2 M Global Theory T finite closure theta ratios of is Cl  0e506fa30060: P2 M Global Theory T finite closure theta ratios of is Cl  0e506fa30060
-- statement:
--   The P2 M Global Theory T finite closure theta ratios of is Cl  0e506fa30060 construction uses the P2 M Global Theory T finite closure theta ratios of is Cl  0e506fa30060 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteClosureThetaRatiosOfIsClStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteClosureThetaRatiosOfIsClStatement.lean#L8-L9

import Mathlib
import Definitions.hex_d5.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteClosureThetaRatiosOfIsCl
import Mathlib
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_99.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteClosureThetaRatiosOfIsClStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_finite_closure_theta_ratios_of_isCl__0e506fa30060 : ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] (S : ThetaSys o Ω) (M : RatModel o Ω) (J : Type) (t : J → Ω), M.IsCl t → Module.Finite (Subfield.closure (Set.range (algebraMap o Ω) ∪ {x | ∃ i j : S.Gam × J, x = S.th j.1 * t j.2 / (S.th i.1 * t i.2)})) Ω := by sorry

alias «GlobalTheory».«T».«finite_closure_theta_ratios_of_isCl'» := P2M_GlobalTheory_T_finite_closure_theta_ratios_of_isCl__0e506fa30060
