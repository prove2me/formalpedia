-- Prove2me | Theorems.hex_9b.hex_d3.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_DegF_of_2d09a5595743
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_DegF_of_2d09a5595743
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:28:27.531429+00:00
-- url     : https://prove2.me/theorems/9bd3bf0c-76ab-5af5-a98b-beb88f3cf089
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows Deg F of 2d09a5595743: P2 M Formalism Main Notions Bridge Lemma  rows Deg F of 2d09a5595743
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows Deg F of 2d09a5595743 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows Deg F of 2d09a5595743 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsDegF.lean#L149-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsDegF.lean#L149-L258

import Definitions.hex_03.hex_74.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDeg
import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDegF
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
variable {eps : ℝ} (Fm : FamP eps) (C1 : ℝ) (X : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, TermTie (Fm.D x i))
  (Y : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x) (u u' : (Fm.D x i).what₂.Word),
    LoopTie (Fm.D x i) (Fm.L x i) (X x hx i) u u' C1)

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_DegF_of_2d09a5595743 (hAdm : VanishingOnXAndXPlus.AdmF Fm C1 X Y) (hAmp : rows_AmpF Fm C1) (hT : rows_TiesF Fm C1 X Y)
    (hKF : rows_KBoundF Fm C1 X Y) : rows_DegF Fm C1 X Y := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_DegF_of» := P2M_Formalism_MainNotions_BridgeLemma__rows_DegF_of_2d09a5595743
