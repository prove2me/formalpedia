-- Prove2me | Theorems.hex_60.hex_d2.Thm_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_minor_mul_unitM
-- name    : Formalism.L2.PairingIndexBounds.Ent.BidetPairing.minor_mul_unitM
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:23:37.717133+00:00
-- url     : https://prove2.me/theorems/60d26490-6de2-5f08-97fd-797bdc2f443e
-- title:
--   Bidet Pairing: minor mul unit M
-- statement:
--   The Bidet Pairing construction uses the minor mul unit M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/EvalIdFrameRowAct.lean#L315-L320
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/EvalIdFrameRowAct.lean#L315-L320

import Definitions.hex_24.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.L2.G.Pend
open Formalism.L2.PairingIndexBounds.Ent.BidetPairing

theorem Formalism.L2.PairingIndexBounds.Ent.BidetPairing.minor_mul_unitM {R : Type*} [CommRing R] {n m : ℕ} (hm : m ≤ n) (Z : Matrix (Fin n) (Fin n) R)
    (I : Fin m → Fin n) :
    (Matrix.of fun p q : Fin m => (Z * unitM R I) (Fin.castLE hm p) (Fin.castLE hm q)) =
      Matrix.of fun p q : Fin m => Z (Fin.castLE hm p) (I q) := by sorry
