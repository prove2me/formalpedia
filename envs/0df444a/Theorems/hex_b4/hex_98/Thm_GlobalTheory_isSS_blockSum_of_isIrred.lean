-- Prove2me | Theorems.hex_b4.hex_98.Thm_GlobalTheory_isSS_blockSum_of_isIrred
-- name    : GlobalTheory.isSS_blockSum_of_isIrred
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:40:14.68462+00:00
-- url     : https://prove2.me/theorems/b498583c-babc-5624-98de-90bac485f8bf
-- title:
--   Global Theory: is SS block Sum of is Irred
-- statement:
--   The Global Theory construction uses the is SS block Sum of is Irred property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BlockSumSemisimple.lean#L9-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BlockSumSemisimple.lean#L9-L66

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_cf.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SemisimplificationConstituents
import Definitions.hex_72.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfSimpleSSup
import Definitions.hex_d0.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockSumSemisimple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory

theorem GlobalTheory.isSS_blockSum_of_isIrred {k Γ : Type} [Field k] [Group Γ] {r t : ℕ}
    (ρ : Γ →* Matrix (Fin r) (Fin r) k) (χ : Fin t → (Γ →* kˣ))
    (hρ : GlobalTheory.IndefiniteRowSideFullHecke.SemisimplificationConstituents.IsIrred (matRep ρ)) : IsSS (GlobalTheory.IndefiniteRowSideFullHecke.SemisimplificationConstituents.blockSum ρ χ) := by sorry
