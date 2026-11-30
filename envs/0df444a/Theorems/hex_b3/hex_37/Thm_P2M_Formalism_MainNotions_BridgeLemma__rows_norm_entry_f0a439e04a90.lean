-- Prove2me | Theorems.hex_b3.hex_37.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_norm_entry_f0a439e04a90
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_norm_entry_f0a439e04a90
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:00:58.525757+00:00
-- url     : https://prove2.me/theorems/b337e2c9-9388-59e6-a1b2-1fdf3bee7189
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows norm entry f0a439e04a90: P2 M Formalism Main Notions Bridge Lemma  rows norm entry f0a439e04a90
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows norm entry f0a439e04a90 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows norm entry f0a439e04a90 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsSiz.lean#L73-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsSiz.lean#L73-L77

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

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_norm_entry_f0a439e04a90 (hrd : 0 < D.host.rdE) (Z : GramM D) (i : Fin (D.R.rS + 1) × Fin (D.R.rS + 1))
    (τ : D.what₂.Tau) : ‖gramEntryFunction D Z i τ‖ = ‖embS D τ (Z i.1 i.2)‖ * (rhoF D i.1 * rhoF D i.2) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_norm_entry» := P2M_Formalism_MainNotions_BridgeLemma__rows_norm_entry_f0a439e04a90
