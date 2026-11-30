-- Prove2me | Theorems.hex_82.hex_84.Thm_P2M_Formalism_MainNotions_BridgeLemma__rowsT_nu_eq_792fb3882516
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rowsT_nu_eq_792fb3882516
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:19:26.147896+00:00
-- url     : https://prove2.me/theorems/8284b304-19ff-5426-b236-b43cef067693
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows T nu eq 792fb3882516: P2 M Formalism Main Notions Bridge Lemma  rows T nu eq 792fb3882516
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows T nu eq 792fb3882516 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows T nu eq 792fb3882516 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L917-L943
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L917-L943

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
variable {D : D7}
variable {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
include Y

theorem P2M_Formalism_MainNotions_BridgeLemma__rowsT_nu_eq_792fb3882516 (hrd : 0 < D.host.rdE) (t : D.s.Term u u') (hG : D.s.Gterm t ≠ 0) (hrel : D.s.relevant t)
    (hD : Dr (X.fl t) (X.fl' t) ≠ 0) (τ : D.what₂.Tau) :
    nuV (Tr D u) (Y.W τ).z (Y.W τ).z' (Y.γ t τ) =
      Tr D u' * Lat.sh (Tu D u) (Tu D u') (X.fl t) (X.fl' t) (embS D τ) ^ 2 := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rowsT_nu_eq» := P2M_Formalism_MainNotions_BridgeLemma__rowsT_nu_eq_792fb3882516
