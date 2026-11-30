-- Prove2me | Theorems.hex_b3.hex_c8.Thm_P2M_LateralTheory_CohomologicalPurity_Cl_le_comp__d0de2709c8cd
-- name    : P2M_LateralTheory_CohomologicalPurity_Cl_le_comp__d0de2709c8cd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:44:25.727418+00:00
-- url     : https://prove2.me/theorems/b3c89bd8-2f58-5682-8b17-e5edaa35b17c
-- title:
--   P2 M Lateral Theory Cohomological Purity Cl le comp  d0de2709c8cd: P2 M Lateral Theory Cohomological Purity Cl le comp  d0de2709c8cd
-- statement:
--   The P2 M Lateral Theory Cohomological Purity Cl le comp  d0de2709c8cd construction uses the P2 M Lateral Theory Cohomological Purity Cl le comp  d0de2709c8cd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDescOSepPf.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDescOSepPf.lean#L23-L25

import Definitions.hex_93.hex_88.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDescPf
import Definitions.hex_4f.hex_36.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDescOSepPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl

theorem P2M_LateralTheory_CohomologicalPurity_Cl_le_comp__d0de2709c8cd {Y Z X : Scheme.{0}} {W : Y.Opens} (f : Y ⟶ Z) (g : Z ⟶ X) (U : X.Opens) (k : Y ⟶ X)
    (hk : f ≫ g = k) (hW : W ≤ k ⁻¹ᵁ U) : W ≤ f ⁻¹ᵁ (g ⁻¹ᵁ U) := by sorry

alias «LateralTheory».«CohomologicalPurity».«Cl».«le_comp'» := P2M_LateralTheory_CohomologicalPurity_Cl_le_comp__d0de2709c8cd
