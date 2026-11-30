-- Prove2me | Theorems.hex_5c.hex_51.Thm_GlobalTheory_MinorDecay_diag_of_inP
-- name    : GlobalTheory.MinorDecay.diag_of_inP
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:04:46.119224+00:00
-- url     : https://prove2.me/theorems/5c51e52d-4d22-56ff-aa91-fddf33cc5f34
-- title:
--   Minor Decay: diag of in P
-- statement:
--   The Minor Decay construction uses the diag of in P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ProdLeadMinorDecay.lean#L29-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ProdLeadMinorDecay.lean#L29-L36

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_e2.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CumulantLowerBoundOfBoundedCentredStatement
import Definitions.hex_9f.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeadMinorExpHermitianEqConvexExpSumStatement
import Definitions.hex_07.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DerivLeadMinorExpHermitianZeroDiagStatement
import Definitions.hex_66.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AbsSumEigenvaluesNoncompactPartLeStatement
import Definitions.hex_90.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HsLeWeightedSumBlockVariancesOfGapStatement
import Definitions.hex_e2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdLeadMinorDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
open GlobalTheory GlobalTheory.MinorDecay

theorem GlobalTheory.MinorDecay.diag_of_inP {n : ℕ} {ε : Fin n → Bool} {X : Matrix (Fin n) (Fin n) ℂ} (h : inP ε X)
    (a : Fin n) : X a a = 0 := by sorry
