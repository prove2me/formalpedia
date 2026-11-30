-- Prove2me | Theorems.hex_8c.hex_c6.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_ch_eq_0e941e726d3a
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_ch_eq_0e941e726d3a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:25:03.524805+00:00
-- url     : https://prove2.me/theorems/8cc67518-e096-4611-b142-04ba2cca5c4f
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows ch eq 0e941e726d3a: P2 M Formalism Main Notions Bridge Lemma  rows ch eq 0e941e726d3a
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows ch eq 0e941e726d3a construction uses the P2 M Formalism Main Notions Bridge Lemma  rows ch eq 0e941e726d3a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L643-L656
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L643-L656

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_29.hex_ec.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsTrm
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
open NumberField
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_ch_eq_0e941e726d3a (hrd : 0 < D.host.rdE) (t : D.s.Term u u') (τ : D.what₂.Tau) :
    chV (Tr D u) (Tr D u') (Y.W τ).z (Y.W τ).z' (Y.γ t τ) =
      Lat.ch (Tu D u) (Tu D u') (X.fl t) (X.fl' t) (embS D τ) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_ch_eq» := P2M_Formalism_MainNotions_BridgeLemma__rows_ch_eq_0e941e726d3a
