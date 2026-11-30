-- Prove2me | Theorems.hex_5e.hex_99.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_psi_nonneg_5eb58b516430
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_psi_nonneg_5eb58b516430
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:00:15.663692+00:00
-- url     : https://prove2.me/theorems/5e993c64-1a94-5f5c-85c1-9149291ede37
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows psi nonneg 5eb58b516430: P2 M Formalism Main Notions Bridge Lemma  rows psi nonneg 5eb58b516430
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows psi nonneg 5eb58b516430 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows psi nonneg 5eb58b516430 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsSiz.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsSiz.lean#L17-L18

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
open Classical

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_psi_nonneg_5eb58b516430 {κ : Type} [Fintype κ] (y : κ → ℂ) : 0 ≤ sumOfSquaredModuli y := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_psi_nonneg» := P2M_Formalism_MainNotions_BridgeLemma__rows_psi_nonneg_5eb58b516430
