-- Prove2me | Theorems.hex_d3.hex_6b.Thm_Formalism_MainNotions_BridgeLemma_one_le_hilbert_schmidt_of_mem
-- name    : Formalism.MainNotions.BridgeLemma.one_le_hilbert_schmidt_of_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:08:30.947073+00:00
-- url     : https://prove2.me/theorems/d36b7a55-c1c5-594a-adf1-57b4634ee130
-- title:
--   Bridge Lemma: one le hilbert schmidt of mem
-- statement:
--   The Bridge Lemma construction uses the one le hilbert schmidt of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/DecayHypothesisOfLargeConstants.lean#L12-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/DecayHypothesisOfLargeConstants.lean#L12-L44

import Definitions.hex_af.hex_b2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_TraceConjMulEqHilbertSchmidt
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_40.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DecayHypothesisOfLargeConstants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexOrder
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S

theorem Formalism.MainNotions.BridgeLemma.one_le_hilbert_schmidt_of_mem {n : ℕ} (ε : Fin n → Bool) (g : Matrix (Fin n) (Fin n) ℂ) (hg : Formalism.REAL.inUJ ε g) (a : Fin n) :
    1 ≤ Formalism.REAL.hs g := by sorry
