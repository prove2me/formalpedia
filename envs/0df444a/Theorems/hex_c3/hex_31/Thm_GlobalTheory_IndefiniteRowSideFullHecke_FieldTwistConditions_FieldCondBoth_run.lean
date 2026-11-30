-- Prove2me | Theorems.hex_c3.hex_31.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FieldTwistConditions_FieldCondBoth_run
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.FieldTwistConditions.FieldCondBoth.run
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:40:58.128634+00:00
-- url     : https://prove2.me/theorems/c3318111-dd91-5fa1-b9bd-b0b2dbcf046e
-- title:
--   Field Cond Both: run
-- statement:
--   The Field Cond Both construction uses the run property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/FieldTwistConditions.lean#L99-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/FieldTwistConditions.lean#L99-L106

import Mathlib
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_19.hex_17.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecCond
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_19.hex_db.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FieldTwistConditions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.L2.Theta
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (zeta)
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.FieldTwistConditions
variable {D : D7}

theorem GlobalTheory.IndefiniteRowSideFullHecke.FieldTwistConditions.FieldCondBoth.run (h : FieldCondBoth D) {p : ℕ} (hp : p = D.host.pde ∨ p = D.host.pde') : FieldCond D p := by sorry
