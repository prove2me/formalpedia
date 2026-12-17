-- Prove2me | Theorems.hex_61.hex_29.Thm_GlobalTheory_FlagZ_TautUniq_vecSec_col
-- name    : GlobalTheory.FlagZ.TautUniq.vecSec_col
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:55:21.06768+00:00
-- url     : https://prove2.me/theorems/61299f8a-0ece-5457-a7ec-0ee904ca0bf3
-- title:
--   Taut Uniq: vec Sec col
-- statement:
--   The Taut Uniq construction uses the vec Sec col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VecSecCol.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VecSecCol.lean#L22-L23

import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_7a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColSec
import Definitions.hex_35.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VecSecCol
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
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.VB
open GlobalTheory GlobalTheory.FlagZ GlobalTheory.FlagZ.TautUniq
variable {ι : Type} [Fintype ι] {N : ℕ}

theorem GlobalTheory.FlagZ.TautUniq.vecSec_col {A : Type} [CommRing A] (y : Sp A ⟶ Sp ℤ) (g : Matrix (Fin N) (Fin N) A) (j : Fin N) :
    vecSec y (fun i => g i j) = Taut.colSec y g j := by sorry
