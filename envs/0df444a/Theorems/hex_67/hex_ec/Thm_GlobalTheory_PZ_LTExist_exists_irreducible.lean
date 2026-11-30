-- Prove2me | Theorems.hex_67.hex_ec.Thm_GlobalTheory_PZ_LTExist_exists_irreducible
-- name    : GlobalTheory.PZ.LTExist.exists_irreducible
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:06:46.718043+00:00
-- url     : https://prove2.me/theorems/67eca69a-2efd-5c48-becc-9d4b6163a1cb
-- title:
--   LTExist: exists irreducible
-- statement:
--   The LTExist construction uses the exists irreducible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FinrankInfMaximalUnramifiedExtension.lean#L222-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FinrankInfMaximalUnramifiedExtension.lean#L222-L224

import Mathlib
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LtSeries
import Definitions.hex_47.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPlaceEmb
import Definitions.hex_59.hex_3e.Def_GroundTheory_LocalFields_KroneckerWeber
import Definitions.hex_77.hex_08.Def_GroundTheory_LocalFields_LubinTateLimitGalois
import Definitions.hex_a7.hex_cb.Def_GroundTheory_LocalFields_MaximalUnramified
import Definitions.hex_0d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankInfMaximalUnramifiedExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GroundTheory.LocalField.FormalGroup
open GlobalTheory GlobalTheory.PZ GlobalTheory.PZ.LTExist
variable (l : ℕ) [Fact l.Prime]
attribute [local instance] omRel
attribute [local instance] om_isValuativeTopology
attribute [local instance] om_valuativeExtension
variable {l}
attribute [local instance] finExt_finiteDimensional

theorem GlobalTheory.PZ.LTExist.exists_irreducible (K : FinExt l) : ∃ π : ↥(OL K), Irreducible π := by sorry
