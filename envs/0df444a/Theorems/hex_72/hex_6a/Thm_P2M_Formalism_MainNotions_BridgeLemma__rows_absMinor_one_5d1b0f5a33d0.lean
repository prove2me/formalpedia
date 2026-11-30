-- Prove2me | Theorems.hex_72.hex_6a.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_absMinor_one_5d1b0f5a33d0
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_absMinor_one_5d1b0f5a33d0
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:01:02.864233+00:00
-- url     : https://prove2.me/theorems/726a4b83-6177-57fb-b146-479fbeead7f6
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows abs Minor one 5d1b0f5a33d0: P2 M Formalism Main Notions Bridge Lemma  rows abs Minor one 5d1b0f5a33d0
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows abs Minor one 5d1b0f5a33d0 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows abs Minor one 5d1b0f5a33d0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsSiz.lean#L84-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsSiz.lean#L84-L88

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

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_absMinor_one_5d1b0f5a33d0 (Z : GramM D) (a b : Fin (D.R.rS + 1)) (τ : D.what₂.Tau) :
    UnitaryVolumeMass.absMinor D Z (rows_one _ a) (rows_one _ b) τ = ‖embS D τ (Z a b)‖ * (rhoF D a * rhoF D b) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_absMinor_one» := P2M_Formalism_MainNotions_BridgeLemma__rows_absMinor_one_5d1b0f5a33d0
