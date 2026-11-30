-- Prove2me | Theorems.hex_ad.hex_e0.Thm_GlobalTheory_ArtinSchreierWitt_fixed_frob
-- name    : GlobalTheory.ArtinSchreierWitt.fixed_frob
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T05:39:25.760157+00:00
-- url     : https://prove2.me/theorems/ade01220-f702-45e5-b8ae-7421f80e973d
-- title:
--   Artin Schreier Witt: fixed frob
-- statement:
--   The Artin Schreier Witt construction uses the fixed frob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobSubMulSurjective.lean#L68-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobSubMulSurjective.lean#L68-L81

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_85.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRingStatement
import Definitions.hex_cf.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobSubMulSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
open GlobalTheory GlobalTheory.ArtinSchreierWitt
open Polynomial

theorem GlobalTheory.ArtinSchreierWitt.fixed_frob (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (b : WittVector p K)
    (hb : WittVector.map (frobenius K p) b = b) : ∃ z : ℤ_[p], b = zlW p K z := by sorry
