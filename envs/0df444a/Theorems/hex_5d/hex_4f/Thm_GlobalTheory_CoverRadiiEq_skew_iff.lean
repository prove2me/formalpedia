-- Prove2me | Theorems.hex_5d.hex_4f.Thm_GlobalTheory_CoverRadiiEq_skew_iff
-- name    : GlobalTheory.CoverRadiiEq.skew_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T05:17:54.548424+00:00
-- url     : https://prove2.me/theorems/5d4f4873-0705-4b03-a42b-6d65aad0b175
-- title:
--   Cover Radii Eq: skew iff
-- statement:
--   The Cover Radii Eq construction uses the skew iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CoveringRadiiIff.lean#L46-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CoveringRadiiIff.lean#L46-L54

import Mathlib
import Definitions.hex_8c.hex_1c.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_CoveringRadii
import Definitions.hex_aa.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_CenteredPerpendicularSets
import Definitions.hex_a1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoveringRadiiIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Finset
noncomputable section
open GlobalTheory GlobalTheory.CoverRadiiEq
open Formalism.MainNotions.S GlobalTheory.Count
variable {A : Type} [CommRing A] {n : ℕ}

theorem GlobalTheory.CoverRadiiEq.skew_iff (s : A →+* A) (J Y : Matrix (Fin n) (Fin n) A) :
    Formalism.UG.cT s Y * J + J * Y = 0 ↔ GlobalTheory.IndefiniteRowSideFullHecke.CenteredPerpendicularSets.IsSkew s J Y := by sorry
