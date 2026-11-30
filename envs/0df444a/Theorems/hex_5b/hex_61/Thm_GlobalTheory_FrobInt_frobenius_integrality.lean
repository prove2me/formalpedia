-- Prove2me | Theorems.hex_5b.hex_61.Thm_GlobalTheory_FrobInt_frobenius_integrality
-- name    : GlobalTheory.FrobInt.frobenius_integrality
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T17:46:34.093209+00:00
-- url     : https://prove2.me/theorems/5b610c77-7a0b-5a02-b880-5092260f0062
-- title:
--   Frob Int: frobenius integrality
-- statement:
--   The Frob Int construction uses the frobenius integrality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusIntegralityWittTiltAinf.lean#L273-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusIntegralityWittTiltAinf.lean#L273-L281

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_b1.hex_19.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ValuationCoeEqNorm
import Definitions.hex_12.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusIntegralityWittTiltAinf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
noncomputable section
open GlobalTheory GlobalTheory.FrobInt

theorem GlobalTheory.FrobInt.frobenius_integrality : ∀ (l : ℕ) [Fact l.Prime] (p q : Type) [Fintype p] [Fintype q]
    (Z : Matrix p q (WCb l)) (S : Matrix p p (Ainf l)) (S' : Matrix q q (Ainf l))
    (Y : Matrix p q (Ainf l)),
    Z.map (frobW l) = S.map (inclW l) * Z * S'.map (inclW l) + Y.map (inclW l) →
    ∀ a b, Z a b ∈ Set.range (inclW l) := by sorry
