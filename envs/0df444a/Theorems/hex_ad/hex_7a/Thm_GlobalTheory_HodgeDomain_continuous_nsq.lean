-- Prove2me | Theorems.hex_ad.hex_7a.Thm_GlobalTheory_HodgeDomain_continuous_nsq
-- name    : GlobalTheory.HodgeDomain.continuous_nsq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:04:23.544726+00:00
-- url     : https://prove2.me/theorems/ad7ae7a5-4e37-583e-8ab1-a5a28997e431
-- title:
--   Hodge Domain: continuous nsq
-- statement:
--   The Hodge Domain construction uses the continuous nsq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/CurvNormNonneg.lean#L36-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/CurvNormNonneg.lean#L36-L39

import Mathlib
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_8c.hex_62.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HPInvEqForm
import Definitions.hex_9b.hex_54.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CurvNormNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.DegreeFormula Formalism.MJ Formalism.UG Formalism.L2.Geo
open scoped ComplexOrder ContDiff
open GlobalTheory GlobalTheory.HodgeDomain
variable {ι n : Type} [Fintype ι] [Fintype n]

theorem GlobalTheory.HodgeDomain.continuous_nsq (M : ι → Matrix n n ℂ) : Continuous (nsq M) := by sorry
