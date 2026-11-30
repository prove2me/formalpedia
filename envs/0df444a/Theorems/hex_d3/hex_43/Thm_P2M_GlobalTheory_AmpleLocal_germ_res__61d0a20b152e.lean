-- Prove2me | Theorems.hex_d3.hex_43.Thm_P2M_GlobalTheory_AmpleLocal_germ_res__61d0a20b152e
-- name    : P2M_GlobalTheory_AmpleLocal_germ_res__61d0a20b152e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:08:59.364838+00:00
-- url     : https://prove2.me/theorems/d3430828-e5e6-4557-b81a-b39221a69359
-- title:
--   P2 M Global Theory Ample Local germ res  61d0a20b152e: P2 M Global Theory Ample Local germ res  61d0a20b152e
-- statement:
--   The P2 M Global Theory Ample Local germ res  61d0a20b152e construction uses the P2 M Global Theory Ample Local germ res  61d0a20b152e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/ExistsOneAddKill.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/ExistsOneAddKill.lean#L34-L36

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsOneAddKill
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open GlobalTheory GlobalTheory.AmpleLocal
variable {Z : Scheme.{0}}

theorem P2M_GlobalTheory_AmpleLocal_germ_res__61d0a20b152e {V W : Z.Opens} (h : V ≤ W) (a : Γ(Z, W)) (z : Z) (hz : z ∈ V) :
    (Z.presheaf.germ V z hz).hom ((Z.presheaf.map (homOfLE h).op).hom a) = (Z.presheaf.germ W z (h hz)).hom a := by sorry

alias «GlobalTheory».«AmpleLocal».«germ_res'» := P2M_GlobalTheory_AmpleLocal_germ_res__61d0a20b152e
