-- Prove2me | Theorems.hex_8c.hex_23.Thm_SplitDihomotopy_sph_eval_0
-- name    : SplitDihomotopy.sph_eval_0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:30:23.541784+00:00
-- url     : https://prove2.me/theorems/8c231f14-f143-512f-a8f0-c7b4afde8fc8
-- title:
--   Split Dihomotopy: sph eval 0
-- statement:
--   The Split Dihomotopy construction uses the sph eval 0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/split_dihomotopy.lean#L154-L158
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/split_dihomotopy.lean#L154-L158

import Definitions.hex_14.hex_c7.Def_Lean4_directed_path_homotopy
import Definitions.hex_d8.hex_2e.Def_Lean4_split_dihomotopy
import Theorems.hex_06.hex_c3.Thm_DirectedMap_coe_coe
import Theorems.hex_da.hex_95.Thm_DirectedMap_coe_comp
import Theorems.hex_ec.hex_b3.Thm_DirectedMap_coe_const
import Theorems.hex_5b.hex_4e.Thm_DirectedMap_coe_id
import Theorems.hex_3f.hex_c5.Thm_DirectedMap_coe_to_continuous_map
import Theorems.hex_22.hex_c2.Thm_DirectedMap_comp_apply
import Theorems.hex_3e.hex_7c.Thm_DirectedMap_comp_assoc
import Theorems.hex_90.hex_66.Thm_DirectedMap_comp_const
import Theorems.hex_59.hex_2e.Thm_DirectedMap_comp_id
import Theorems.hex_1f.hex_2c.Thm_DirectedMap_const_apply
import Theorems.hex_4a.hex_c6.Thm_DirectedMap_const_comp
import Theorems.hex_92.hex_ff.Thm_DirectedMap_id_apply
import Theorems.hex_0b.hex_71.Thm_DirectedMap_id_comp
import Theorems.hex_88.hex_70.Thm_DirectedMap_prod_const_fst_apply
import Theorems.hex_b6.hex_9e.Thm_DirectedMap_prod_const_snd_apply
import Theorems.hex_91.hex_88.Thm_DirectedMap_toFun_eq_coe
import Theorems.hex_16.hex_4d.Thm_Fraction_Fraction_coe
import Theorems.hex_29.hex_e6.Thm_Fraction_ofPos_coe
attribute [local simp] DirectedMap.coe_coe
attribute [local simp] DirectedMap.coe_comp
attribute [local simp] DirectedMap.coe_const
attribute [local simp] DirectedMap.coe_id
attribute [local simp] DirectedMap.coe_to_continuous_map
attribute [local simp] DirectedMap.comp_apply
attribute [local simp] DirectedMap.comp_assoc
attribute [local simp] DirectedMap.comp_const
attribute [local simp] DirectedMap.comp_id
attribute [local simp] DirectedMap.const_apply
attribute [local simp] DirectedMap.const_comp
attribute [local simp] DirectedMap.id_apply
attribute [local simp] DirectedMap.id_comp
attribute [local simp] DirectedMap.prod_const_fst_apply
attribute [local simp] DirectedMap.prod_const_snd_apply
attribute [local simp] DirectedMap.toFun_eq_coe
attribute [local simp] Fraction.Fraction_coe
attribute [local simp] Fraction.ofPos_coe


set_option autoImplicit true
open DirectedMap
open scoped unitInterval
open SplitDihomotopy
variable {X : dTopCat}

theorem SplitDihomotopy.sph_eval_0 {f g : D(I, X)} (F : Dihomotopy f g) (T : I) :
    (SecondPartHorizontallyDihomotopy F T).eval_at_right 0 = (F.eval_at_right T).cast (by { simp; rfl }) (by { simp; rfl }) := by sorry
