-- Prove2me | Theorems.hex_c9.hex_c6.Thm_GlobalTheory_T_minPadicValPowSubOneCoprime_eq_closedFormula
-- name    : GlobalTheory.T.minPadicValPowSubOneCoprime_eq_closedFormula
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:42:30.994862+00:00
-- url     : https://prove2.me/theorems/c9c63e44-26b0-5307-ad84-ea4a18378dc6
-- title:
--   T: min Padic Val Pow Sub One Coprime eq closed Formula
-- statement:
--   The T construction uses the min Padic Val Pow Sub One Coprime eq closed Formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MinPadicValPowSubOneCoprimeEqClosedFormulaStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MinPadicValPowSubOneCoprimeEqClosedFormulaStatement.lean#L10-L11

import Mathlib
import Definitions.hex_3a.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinPadicValPowSubOneCoprimeEqClosedFormula
import Mathlib
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZetaValueIdeals
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_eb.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateWideInd
import Definitions.hex_f7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinPadicValPowSubOneCoprimeEqClosedFormulaStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.IndefiniteRowSideFullHecke.ZetaValueIdeals GlobalTheory.ZetaDenom
open scoped nonZeroDivisors
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.minPadicValPowSubOneCoprime_eq_closedFormula : Formalism.PairingDivisionLocalBalance.MinVal → ∀ l n : ℕ, l.Prime → 2 ≤ n → Even n → mMin l n = Formalism.PairingDivisionLocalBalance.mE l n := by sorry
