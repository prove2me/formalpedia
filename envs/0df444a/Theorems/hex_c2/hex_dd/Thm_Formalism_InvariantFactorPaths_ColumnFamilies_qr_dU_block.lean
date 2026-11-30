-- Prove2me | Theorems.hex_c2.hex_dd.Thm_Formalism_InvariantFactorPaths_ColumnFamilies_qr_dU_block
-- name    : Formalism.InvariantFactorPaths.ColumnFamilies.qr_dU_block
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T07:28:00.330025+00:00
-- url     : https://prove2.me/theorems/c2dddf3d-4a10-49bc-82ec-6a09a53f2729
-- title:
--   Column Families: qr d U block
-- statement:
--   The Column Families construction uses the qr d U block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/DualWeylCoordinates/DualWeylProofs/KStableHighestWeightVector.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/DualWeylCoordinates/DualWeylProofs/KStableHighestWeightVector.lean#L26-L28

import Definitions.hex_28.hex_5c.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_HighestWeightIntegral
import Definitions.hex_9a.hex_d3.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_KStableHighestWeightVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.ColumnFamilies
variable {m : ℕ} [NeZero m] {lam : Fin (m + 1) → ℤ} {nu : Fin m → ℤ} {R : Type} [CommRing R]
  {h : GL (Fin (m + 1)) R} {g1 : GL (Fin m) R} {t : Rˣ}

theorem Formalism.InvariantFactorPaths.ColumnFamilies.qr_dU_block (hb : IsBlock h g1 t) : qc_dU h = t * qc_dU g1 := by sorry
