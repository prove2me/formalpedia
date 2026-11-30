-- Prove2me | Theorems.hex_c1.hex_a1.Thm_P2M_Formalism_MainNotions_BridgeLemma__rowsT_shV_pos_ebc5bba62c63
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rowsT_shV_pos_ebc5bba62c63
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:59:57.019267+00:00
-- url     : https://prove2.me/theorems/c1a1f527-c20b-52a9-a031-d549fcc63843
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows T sh V pos ebc5bba62c63: P2 M Formalism Main Notions Bridge Lemma  rows T sh V pos ebc5bba62c63
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows T sh V pos ebc5bba62c63 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows T sh V pos ebc5bba62c63 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L764-L786
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L764-L786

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
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
include Y

theorem P2M_Formalism_MainNotions_BridgeLemma__rowsT_shV_pos_ebc5bba62c63 (hrd : 0 < D.host.rdE) (t : D.s.Term u u') (hG : D.s.Gterm t ≠ 0) (hrel : D.s.relevant t)
    (τ : D.what₂.Tau) (hD : DminN (Y.W τ).z (Y.W τ).z' (Y.γ t τ) D.R.rS ≠ 0) :
    0 < shV (Tr D u) (Tr D u') (Y.W τ).z (Y.W τ).z' (Y.γ t τ) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rowsT_shV_pos» := P2M_Formalism_MainNotions_BridgeLemma__rowsT_shV_pos_ebc5bba62c63
