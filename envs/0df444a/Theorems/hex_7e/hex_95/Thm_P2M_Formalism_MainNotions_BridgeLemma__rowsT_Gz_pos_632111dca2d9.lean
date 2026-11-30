-- Prove2me | Theorems.hex_7e.hex_95.Thm_P2M_Formalism_MainNotions_BridgeLemma__rowsT_Gz_pos_632111dca2d9
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rowsT_Gz_pos_632111dca2d9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:00:10.774045+00:00
-- url     : https://prove2.me/theorems/7e958dc8-347e-5ce9-a9f0-235976b5e732
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows T Gz pos 632111dca2d9: P2 M Formalism Main Notions Bridge Lemma  rows T Gz pos 632111dca2d9
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows T Gz pos 632111dca2d9 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows T Gz pos 632111dca2d9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L736-L742
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L736-L742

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

theorem P2M_Formalism_MainNotions_BridgeLemma__rowsT_Gz_pos_632111dca2d9 (hrd : 0 < D.host.rdE) (t : D.s.Term u u') (hG : D.s.Gterm t ≠ 0) (hrel : D.s.relevant t)
    (τ : D.what₂.Tau) : 0 < Gz D (Tu D u) (Tu D u') (termGramMatrix X t) τ := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rowsT_Gz_pos» := P2M_Formalism_MainNotions_BridgeLemma__rowsT_Gz_pos_632111dca2d9
