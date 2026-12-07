-- Prove2me | Theorems.hex_6d.hex_c4.Thm_GlobalTheory_TriBasis_revLex_lt
-- name    : GlobalTheory.TriBasis.revLex_lt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:15:34.581478+00:00
-- url     : https://prove2.me/theorems/6dc43f38-ee5a-57a3-bdb8-72395fffa67e
-- title:
--   Tri Basis: rev Lex lt
-- statement:
--   The Tri Basis construction uses the rev Lex lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TriangularSystemMonomialProductsBasis.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TriangularSystemMonomialProductsBasis.lean#L13-L15

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_99.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TriangularSystemMonomialProductsBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open GlobalTheory GlobalTheory.TriBasis

theorem GlobalTheory.TriBasis.revLex_lt {β γ : ℕ →₀ ℕ} (i : ℕ) (h1 : ∀ j, i < j → β j = γ j) (h2 : β i < γ i) :
    revLex.toSyn β < revLex.toSyn γ := by sorry
