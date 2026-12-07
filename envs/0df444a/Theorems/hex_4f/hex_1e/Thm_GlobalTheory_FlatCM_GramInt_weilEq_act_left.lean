-- Prove2me | Theorems.hex_4f.hex_1e.Thm_GlobalTheory_FlatCM_GramInt_weilEq_act_left
-- name    : GlobalTheory.FlatCM.GramInt.weilEq_act_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:07:50.502865+00:00
-- url     : https://prove2.me/theorems/4f1e8414-87d6-55f0-995b-bb25960d5636
-- title:
--   Gram Int: weil Eq act left
-- statement:
--   The Gram Int construction uses the weil Eq act left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmHomGramFormIntegralCoordinateLattice.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmHomGramFormIntegralCoordinateLattice.lean#L20-L27

import Mathlib
import Definitions.hex_46.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLinearHomProd
import Definitions.hex_7a.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGramMatricesCmUnitaryShimuraObject
import Definitions.hex_19.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingCompatibleAddFirstSlotComplexStatement
import Definitions.hex_a9.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingCompatibleAddSecondSlotComplexStatement
import Definitions.hex_a1.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingCompatibleScalarSecondSlotConjStatement
import Definitions.hex_62.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalarEqOfWeilPairingEqPrincipalCMTripleStatement
import Definitions.hex_36.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmHomGramFormIntegralCoordinateLattice
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.FlatCM GlobalTheory.FlatCM.GramInt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.FlatCM.GramInt.weilEq_act_left {A B : PAT H (Sp (𝓞 K))} {f g : A.t.G ⟶ B.t.G} {r : 𝓞 E} {k : Type} [Field k]
    {t : Sp k ⟶ Sp (𝓞 K)} (s : 𝓞 E) (h : WeilEq B.t.PP.L f g A.t.PP.L (A.t.act.act r) (𝟙 _) t) :
    WeilEq B.t.PP.L (A.t.act.act s ≫ f) g A.t.PP.L (A.t.act.act (s * r)) (𝟙 _) t := by sorry
