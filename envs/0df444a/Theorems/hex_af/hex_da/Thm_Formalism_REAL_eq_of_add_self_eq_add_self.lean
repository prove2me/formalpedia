-- Prove2me | Theorems.hex_af.hex_da.Thm_Formalism_REAL_eq_of_add_self_eq_add_self
-- name    : Formalism.REAL.eq_of_add_self_eq_add_self
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T05:06:07.935426+00:00
-- url     : https://prove2.me/theorems/afda6487-ac87-457e-990d-45848128990a
-- title:
--   REAL: eq of add self eq add self
-- statement:
--   The REAL construction uses the eq of add self eq add self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/RealPlaceAnalysis/RealPlaceTaylor/IndefiniteUnitaryPreservesForm.lean#L55-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/RealPlaceAnalysis/RealPlaceTaylor/IndefiniteUnitaryPreservesForm.lean#L55-L59

import Definitions.hex_83.hex_17.Def_Formalism_RealPlaceAnalysis_Complexify
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section
open Formalism Formalism.REAL
variable {n : ℕ}

theorem Formalism.REAL.eq_of_add_self_eq_add_self {A B : Matrix (Fin n) (Fin n) ℂ} (h : A + A = B + B) : A = B := by sorry
