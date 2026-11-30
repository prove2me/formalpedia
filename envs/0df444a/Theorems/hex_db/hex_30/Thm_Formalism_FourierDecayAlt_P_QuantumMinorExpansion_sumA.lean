-- Prove2me | Theorems.hex_db.hex_30.Thm_Formalism_FourierDecayAlt_P_QuantumMinorExpansion_sumA
-- name    : Formalism.FourierDecayAlt.P.QuantumMinorExpansion.sumA
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T17:10:50.587091+00:00
-- url     : https://prove2.me/theorems/db307215-82f3-41cd-865b-7cf554949468
-- title:
--   Quantum Minor Expansion: sum A
-- statement:
--   The Quantum Minor Expansion construction uses the sum A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QuantumMinorExpansion.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QuantumMinorExpansion.lean#L34-L38

import Definitions.hex_32.hex_1b.Def_Formalism_HermitianCurvature_StatementQr
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_26.hex_27.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuantumDetHighestWeightHolds
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_bf.hex_5f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_GeneratorCommutatorQuantumDet
import Definitions.hex_45.hex_98.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuantumMinorExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Polynomial
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.QuantumMinorExpansion
open Formalism.REAL Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P.Qx6
variable {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ} (E : Fin n → Fin n → A)

theorem Formalism.FourierDecayAlt.P.QuantumMinorExpansion.sumA (hE : GlRel E) {N : ℕ} (a b : Fin (N + 1) → Fin n) (q c : Fin (N + 1)) (w : ℂ) :
    ∑ x : Fin (N + 1), ((-1 : ℤ) ^ (x : ℕ)) •
        (qminor E (a ∘ q.succAbove) (b ∘ x.succAbove) (w - 1) * Tm E w (a c) (b x)) =
      if c = q then ((-1 : ℤ) ^ (q : ℕ)) • qminor E a b w else 0 := by sorry
