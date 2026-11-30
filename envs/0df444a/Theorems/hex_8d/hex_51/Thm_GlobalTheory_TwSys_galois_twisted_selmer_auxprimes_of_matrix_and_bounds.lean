-- Prove2me | Theorems.hex_8d.hex_51.Thm_GlobalTheory_TwSys_galois_twisted_selmer_auxprimes_of_matrix_and_bounds
-- name    : GlobalTheory.TwSys.galois_twisted_selmer_auxprimes_of_matrix_and_bounds
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T23:16:04.104636+00:00
-- url     : https://prove2.me/theorems/8d51b58c-ff95-5e2b-bd0a-3f4212d55224
-- title:
--   Tw Sys: galois twisted selmer auxprimes of matrix and bounds
-- statement:
--   The Tw Sys construction uses the galois twisted selmer auxprimes of matrix and bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisTwistedSelmerAuxprimesOfMatrixAndBounds.lean#L47-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisTwistedSelmerAuxprimesOfMatrixAndBounds.lean#L47-L63

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_86.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisTwistedSelmerAuxprimesOfMatrixAndBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwSys

theorem GlobalTheory.TwSys.galois_twisted_selmer_auxprimes_of_matrix_and_bounds : ∀ (D : Formalism.BasicNotions.D7) (N : NData D.R D.host D.what₂)
    (X : NTw D.R D.host D.what₂ D.LL0 N) (bkP : BKPh X),
    ThmS bkP → SelmerLengthsByDeterminant bkP → ResidualBoundOddPrimes bkP → ThmC bkP → GaloisSideTwistedSelmerAuxiliaryPrimes bkP := by sorry
