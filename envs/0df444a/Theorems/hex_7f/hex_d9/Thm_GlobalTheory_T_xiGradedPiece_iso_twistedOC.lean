-- Prove2me | Theorems.hex_7f.hex_d9.Thm_GlobalTheory_T_xiGradedPiece_iso_twistedOC
-- name    : GlobalTheory.T.xiGradedPiece_iso_twistedOC
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:41:33.296555+00:00
-- url     : https://prove2.me/theorems/7fd9444f-110b-57a1-a493-6e967a651e51
-- title:
--   T: xi Graded Piece iso twisted OC
-- statement:
--   The T construction uses the xi Graded Piece iso twisted OC property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/XiGradedPieceIsoTwistedOCStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/XiGradedPieceIsoTwistedOCStatement.lean#L9-L10

import Mathlib
import Definitions.hex_fd.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XiGradedPieceIsoTwistedOC
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_43.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XiGradedPieceIsoTwistedOCStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.xiGradedPiece_iso_twistedOC : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (i : ℤ), ∃ Φ : Qab (AinfSub l) (xiU AI) i (i + 1) →+ PadicComplex l, Function.Injective Φ ∧ Set.range Φ = {y | ‖y‖ ≤ 1} ∧ (∀ (z : ℤ_[l]) x, Φ (z • x) = zC z * Φ x) ∧ ∀ g : GQ l, g (P.ζQ 1) = P.ζQ 1 → ∀ x, Φ (actQab (xiOK AI) i (i + 1) g x) = chiC P.χQ i g * AI.actC g (Φ x) := by sorry
