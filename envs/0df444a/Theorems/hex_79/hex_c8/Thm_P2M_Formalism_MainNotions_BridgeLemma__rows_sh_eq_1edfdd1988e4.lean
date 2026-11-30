-- Prove2me | Theorems.hex_79.hex_c8.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_sh_eq_1edfdd1988e4
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_sh_eq_1edfdd1988e4
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:19:42.189469+00:00
-- url     : https://prove2.me/theorems/79c8dba5-5810-576b-98fb-a9a5aa552bf2
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows sh eq 1edfdd1988e4: P2 M Formalism Main Notions Bridge Lemma  rows sh eq 1edfdd1988e4
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows sh eq 1edfdd1988e4 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows sh eq 1edfdd1988e4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L658-L662
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L658-L662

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

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_sh_eq_1edfdd1988e4 (hrd : 0 < D.host.rdE) (t : D.s.Term u u') (τ : D.what₂.Tau) :
    shV (Tr D u) (Tr D u') (Y.W τ).z (Y.W τ).z' (Y.γ t τ) =
      Lat.sh (Tu D u) (Tu D u') (X.fl t) (X.fl' t) (embS D τ) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_sh_eq» := P2M_Formalism_MainNotions_BridgeLemma__rows_sh_eq_1edfdd1988e4
