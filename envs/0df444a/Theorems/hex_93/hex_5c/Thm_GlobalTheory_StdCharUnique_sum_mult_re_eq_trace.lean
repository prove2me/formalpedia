-- Prove2me | Theorems.hex_93.hex_5c.Thm_GlobalTheory_StdCharUnique_sum_mult_re_eq_trace
-- name    : GlobalTheory.StdCharUnique.sum_mult_re_eq_trace
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T07:58:13.166478+00:00
-- url     : https://prove2.me/theorems/935cf4c5-89e0-5dc5-8f2c-7122f48354d0
-- title:
--   Std Char Unique: sum mult re eq trace
-- statement:
--   The Std Char Unique construction uses the sum mult re eq trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsUniqueIsStandardAdeleCharUnramifiedCMBase.lean#L13-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsUniqueIsStandardAdeleCharUnramifiedCMBase.lean#L13-L31

import Mathlib
import Definitions.hex_c9.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LocalDualIndex
import Definitions.hex_bc.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueIsStdChar
import Definitions.hex_8c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUniqueIsStandardAdeleCharUnramifiedCMBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.LocalDualIndex
open GlobalTheory GlobalTheory.StdCharUnique
variable (F : Type) [Field F] [NumberField F]

theorem GlobalTheory.StdCharUnique.sum_mult_re_eq_trace (x : F) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * (w.embedding x).re = ((Algebra.trace ℚ F x : ℚ) : ℝ) := by sorry
