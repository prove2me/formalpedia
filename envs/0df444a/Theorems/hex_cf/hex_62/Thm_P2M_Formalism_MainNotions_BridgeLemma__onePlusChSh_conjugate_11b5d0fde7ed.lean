-- Prove2me | Theorems.hex_cf.hex_62.Thm_P2M_Formalism_MainNotions_BridgeLemma__onePlusChSh_conjugate_11b5d0fde7ed
-- name    : P2M_Formalism_MainNotions_BridgeLemma__onePlusChSh_conjugate_11b5d0fde7ed
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:00:09.585743+00:00
-- url     : https://prove2.me/theorems/cf62533d-9546-5618-b216-dcfb525dc8ea
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  one Plus Ch Sh conjugate 11b5d0fde7ed: P2 M Formalism Main Notions Bridge Lemma  one Plus Ch Sh conjugate 11b5d0fde7ed
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  one Plus Ch Sh conjugate 11b5d0fde7ed construction uses the P2 M Formalism Main Notions Bridge Lemma  one Plus Ch Sh conjugate 11b5d0fde7ed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L689-L691
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L689-L691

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

theorem P2M_Formalism_MainNotions_BridgeLemma__onePlusChSh_conjugate_11b5d0fde7ed (T T' : ℕ) (F : LFlag (hS D) D.R.rS (T : D.host.E)) (F' : LFlag (hS D) D.R.rS (T' : D.host.E))
    (φ : D.host.E →+* ℂ) : onePlusChSh T T' F F' (ComplexEmbedding.conjugate φ) = onePlusChSh T T' F F' φ := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«onePlusChSh_conjugate» := P2M_Formalism_MainNotions_BridgeLemma__onePlusChSh_conjugate_11b5d0fde7ed
