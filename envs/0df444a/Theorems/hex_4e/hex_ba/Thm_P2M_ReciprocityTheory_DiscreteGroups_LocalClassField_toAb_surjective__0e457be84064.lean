-- Prove2me | Theorems.hex_4e.hex_ba.Thm_P2M_ReciprocityTheory_DiscreteGroups_LocalClassField_toAb_surjective__0e457be84064
-- name    : P2M_ReciprocityTheory_DiscreteGroups_LocalClassField_toAb_surjective__0e457be84064
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:50:35.337032+00:00
-- url     : https://prove2.me/theorems/4ebafefb-acee-5010-bfdb-638dc3dbf546
-- title:
--   P2 M Reciprocity Theory Discrete Groups Local Class Field to Ab surjective  0e457be84064: P2 M Reciprocity Theory Discrete Groups Local Class Field to Ab surjective  0e457be84064
-- statement:
--   The P2 M Reciprocity Theory Discrete Groups Local Class Field to Ab surjective  0e457be84064 construction uses the P2 M Reciprocity Theory Discrete Groups Local Class Field to Ab surjective  0e457be84064 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/TransportC.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/TransportC.lean#L15-L16

import Mathlib
import Definitions.hex_31.hex_c8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_TransportDefs
import Definitions.hex_05.hex_41.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_TransportA
import Definitions.hex_34.hex_92.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_TransportB
import Definitions.hex_9d.hex_29.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecArtin
import Definitions.hex_ba.hex_d3.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_Existence
import Definitions.hex_29.hex_6a.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_TransportC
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

theorem P2M_ReciprocityTheory_DiscreteGroups_LocalClassField_toAb_surjective__0e457be84064 (F : Type) [Field F] (a : Field.absoluteGaloisGroupAbelianization F) :
    ∃ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, toAb F g = a := by sorry

alias «ReciprocityTheory».«DiscreteGroups».«LocalClassField».«toAb_surjective'» := P2M_ReciprocityTheory_DiscreteGroups_LocalClassField_toAb_surjective__0e457be84064
