-- Prove2me | Theorems.hex_ad.hex_df.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_chRatio_eq_fba26ae3cdb4
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_chRatio_eq_fba26ae3cdb4
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T09:20:02.862796+00:00
-- url     : https://prove2.me/theorems/addfdc29-1403-4a33-8445-fe69407eea99
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows ch Ratio eq fba26ae3cdb4: P2 M Formalism Main Notions Bridge Lemma  rows ch Ratio eq fba26ae3cdb4
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows ch Ratio eq fba26ae3cdb4 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows ch Ratio eq fba26ae3cdb4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L676-L683
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L676-L683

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

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_chRatio_eq_fba26ae3cdb4 (hrd : 0 < D.host.rdE) (t : D.s.Term u u') (τ : D.what₂.Tau) :
    chRatio (Tr D u) (Tr D u') (Y.W τ).z (Y.W τ).z' (Y.γ t τ) =
      onePlusChSh (Tu D u) (Tu D u') (X.fl t) (X.fl' t) (embS D τ) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_chRatio_eq» := P2M_Formalism_MainNotions_BridgeLemma__rows_chRatio_eq_fba26ae3cdb4
