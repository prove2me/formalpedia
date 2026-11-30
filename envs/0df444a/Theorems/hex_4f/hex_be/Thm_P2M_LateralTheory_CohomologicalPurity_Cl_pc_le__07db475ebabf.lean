-- Prove2me | Theorems.hex_4f.hex_be.Thm_P2M_LateralTheory_CohomologicalPurity_Cl_pc_le__07db475ebabf
-- name    : P2M_LateralTheory_CohomologicalPurity_Cl_pc_le__07db475ebabf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:38:59.783929+00:00
-- url     : https://prove2.me/theorems/4fbeec57-d6a7-4d6c-b2d8-e4b681f6f63f
-- title:
--   P2 M Lateral Theory Cohomological Purity Cl pc le  07db475ebabf: P2 M Lateral Theory Cohomological Purity Cl pc le  07db475ebabf
-- statement:
--   The P2 M Lateral Theory Cohomological Purity Cl pc le  07db475ebabf construction uses the P2 M Lateral Theory Cohomological Purity Cl pc le  07db475ebabf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDescPf.lean#L69-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDescPf.lean#L69-L73

import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
import Definitions.hex_93.hex_88.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDescPf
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
variable {q : ℕ} {X : Scheme.{0}} {U : X.Opens}

theorem P2M_LateralTheory_CohomologicalPurity_Cl_pc_le__07db475ebabf (p : Pc U) : p.j.opensRange.ι ⁻¹ᵁ U ≤ p.j.isoOpensRange.inv ⁻¹ᵁ p.V := by sorry

alias «LateralTheory».«CohomologicalPurity».«Cl».«pc_le'» := P2M_LateralTheory_CohomologicalPurity_Cl_pc_le__07db475ebabf
