-- Prove2me | Theorems.hex_a6.hex_59.Thm_GlobalTheory_UnitarySplit_continuous_finPart
-- name    : GlobalTheory.UnitarySplit.continuous_finPart
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:39:21.907584+00:00
-- url     : https://prove2.me/theorems/a659fe5e-400f-579e-8a15-b06c70c84413
-- title:
--   Unitary Split: continuous fin Part
-- statement:
--   The Unitary Split construction uses the continuous fin Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/DefiniteUnitaryRealApproxAndFiniteInfiniteSplit.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/DefiniteUnitaryRealApproxAndFiniteInfiniteSplit.lean#L33-L37

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_41.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAdelicExtensionOfAlgebraicWeightDefiniteUn
import Definitions.hex_de.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DefiniteUnitaryRealApproxAndFiniteInfiniteSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.UnitarySplit
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.UnitarySplit.continuous_finPart : Continuous (finPart (E := E) (n := n)) := by sorry
