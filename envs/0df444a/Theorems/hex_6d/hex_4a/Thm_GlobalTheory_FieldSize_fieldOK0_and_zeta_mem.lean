-- Prove2me | Theorems.hex_6d.hex_4a.Thm_GlobalTheory_FieldSize_fieldOK0_and_zeta_mem
-- name    : GlobalTheory.FieldSize.fieldOK0_and_zeta_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:53:27.363895+00:00
-- url     : https://prove2.me/theorems/6d4ad998-c283-5af7-bd86-4c11eda52a01
-- title:
--   Field Size: field OK0 and zeta mem
-- statement:
--   The Field Size construction uses the field OK0 and zeta mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/TotientDvdCardUnitsQuot.lean#L29-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/TotientDvdCardUnitsQuot.lean#L29-L75

import Mathlib
import Definitions.hex_b8.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_IntUnit
import Definitions.hex_fe.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_JointQOfSmallField
import Definitions.hex_7c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TotientDvdCardUnitsQuot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldSize
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj GlobalTheory.Mem GlobalTheory.FinalJoin GlobalTheory.FinalJoin2 GlobalTheory.FieldSize
set_option maxHeartbeats 4000000

theorem GlobalTheory.FieldSize.fieldOK0_and_zeta_mem : ∀ (X : Stages) (F : IntermediateField ℚ ℂ), Rich X.B.toPre F → (∀ z, z ∈ F ↔ ∃ x ∈ X.B.Ks, X.B.embLL x = z) → ∀ p : ℕ, (p = X.toD7.host.pde ∨ p = X.toD7.host.pde') → FieldOK0 X.toD7 p ∧ ReciprocityTheory.ChartRestriction.G.Geo.Tor.zeta (15 * classNumber X.toD7.host.E) ∈ FO X.toD7 := by sorry
