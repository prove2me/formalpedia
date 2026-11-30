-- Prove2me | Theorems.hex_86.hex_fe.Thm_Formalism_L2_PairingIndexBounds_Ent_ConjugatePartitionShape_colH_le_of
-- name    : Formalism.L2.PairingIndexBounds.Ent.ConjugatePartitionShape.colH_le_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:22:55.598117+00:00
-- url     : https://prove2.me/theorems/86fe3591-4307-5b66-a80a-16f537b0ebcc
-- title:
--   Conjugate Partition Shape: col H le of
-- statement:
--   The Conjugate Partition Shape construction uses the col H le of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/ShapeEvenHolds.lean#L27-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/ShapeEvenHolds.lean#L27-L36

import Definitions.hex_26.hex_74.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_CoefProd
import Mathlib
import Definitions.hex_79.hex_4d.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_ShapeEvenHolds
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
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS
open Formalism.L2.PairingIndexBounds.Ent.ConjugatePartitionShape
variable {n : ℕ} {ν : Fin n → ℕ}

theorem Formalism.L2.PairingIndexBounds.Ent.ConjugatePartitionShape.colH_le_of (hν : Antitone ν) {k : ℕ} (t : Fin n) (h : ν t ≤ k) : colH ν k ≤ t.val := by sorry
