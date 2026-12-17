-- Prove2me | Theorems.hex_4c.hex_4b.Thm_GlobalTheory_FlagZ_TautUniq_vecSec_injective
-- name    : GlobalTheory.FlagZ.TautUniq.vecSec_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:55:18.598347+00:00
-- url     : https://prove2.me/theorems/4c4bd70f-bb69-5747-b169-59cf6596e214
-- title:
--   Taut Uniq: vec Sec injective
-- statement:
--   The Taut Uniq construction uses the vec Sec injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StepMapSectionRange.lean#L28-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StepMapSectionRange.lean#L28-L38

import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_7a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColSec
import Definitions.hex_35.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VecSecCol
import Definitions.hex_1c.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepMapSectionRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.FlagZ
  GlobalTheory.FlagZ.TautUniq
open GlobalTheory GlobalTheory.FlagZ GlobalTheory.FlagZ.TautUniq

theorem GlobalTheory.FlagZ.TautUniq.vecSec_injective {N : ℕ} {A : Type} [CommRing A] (y : Sp A ⟶ Sp ℤ) :
    Function.Injective (vecSec (N := N) y) := by sorry
