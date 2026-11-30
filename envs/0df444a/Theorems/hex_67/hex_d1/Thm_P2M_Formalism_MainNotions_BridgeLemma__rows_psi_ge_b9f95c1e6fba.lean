-- Prove2me | Theorems.hex_67.hex_d1.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_psi_ge_b9f95c1e6fba
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_psi_ge_b9f95c1e6fba
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:01:05.431156+00:00
-- url     : https://prove2.me/theorems/67d1cb0a-5c24-517d-b0c1-fb6abba740c5
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows psi ge b9f95c1e6fba: P2 M Formalism Main Notions Bridge Lemma  rows psi ge b9f95c1e6fba
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows psi ge b9f95c1e6fba construction uses the P2 M Formalism Main Notions Bridge Lemma  rows psi ge b9f95c1e6fba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsSiz.lean#L106-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsSiz.lean#L106-L127

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_70.hex_1d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsSiz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_psi_ge_b9f95c1e6fba (hrd : 0 < D.host.rdE) (Z : GramM D) (M : ℝ) (hM : 1 ≤ M)
    (hred : ∀ (j : ℕ) (I J : Fin j ↪o Fin (D.R.rS + 1)), (Z.submatrix I J).det ≠ 0 →
      ∏ τ, max 1 (UnitaryVolumeMass.absMinor D Z I J τ) ≤ M) (i : Fin (D.R.rS + 1) × Fin (D.R.rS + 1)) :
    (M ^ 3)⁻¹ ≤ sumOfSquaredModuli (gramEntryFunction D Z i) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_psi_ge» := P2M_Formalism_MainNotions_BridgeLemma__rows_psi_ge_b9f95c1e6fba
