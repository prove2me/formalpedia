-- Prove2me | Theorems.hex_d4.hex_99.Thm_P2M_ReciprocityTheory_DiscreteGroups_LocalClassField_Model_exists_corr__d4200ec9260b
-- name    : P2M_ReciprocityTheory_DiscreteGroups_LocalClassField_Model_exists_corr__d4200ec9260b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:48:43.121974+00:00
-- url     : https://prove2.me/theorems/d4998bda-8f72-4629-b813-78a7ef905c25
-- title:
--   P2 M Reciprocity Theory Discrete Groups Local Class Field Model exists corr  d4200ec9260b: P2 M Reciprocity Theory Discrete Groups Local Class Field Model exists corr  d4200ec9260b
-- statement:
--   The P2 M Reciprocity Theory Discrete Groups Local Class Field Model exists corr  d4200ec9260b construction uses the P2 M Reciprocity Theory Discrete Groups Local Class Field Model exists corr  d4200ec9260b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/TransportB.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/TransportB.lean#L33-L35

import Mathlib
import Definitions.hex_31.hex_c8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_TransportDefs
import Definitions.hex_81.hex_ee.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpen
import Definitions.hex_02.hex_a8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GabLim
import Definitions.hex_cf.hex_3d.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_TransportBA
import Definitions.hex_66.hex_15.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_TransportBB
import Definitions.hex_a5.hex_13.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_TransportBC
import Definitions.hex_34.hex_92.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_TransportB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ValuativeRel Function
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] {p : ℕ} [Fact p.Prime]
  (m : Model K p)

theorem P2M_ReciprocityTheory_DiscreteGroups_LocalClassField_Model_exists_corr__d4200ec9260b (L' : IntermediateField ℚ_[p] (PadicAlgCl p)) (h : m.K' ≤ L') :
    ∃ L : IntermediateField K (AlgebraicClosure K), m.Corr L L' := by sorry

alias «ReciprocityTheory».«DiscreteGroups».«LocalClassField».«Model».«exists_corr'» := P2M_ReciprocityTheory_DiscreteGroups_LocalClassField_Model_exists_corr__d4200ec9260b
