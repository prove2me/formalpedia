-- Prove2me | Theorems.hex_6f.hex_2e.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_RowsF_of_one_b3f4254b57ad
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_RowsF_of_one_b3f4254b57ad
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:28:16.330129+00:00
-- url     : https://prove2.me/theorems/6f2e3958-bd93-54aa-bf48-6bc97a4d4595
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows Rows F of one b3f4254b57ad: P2 M Formalism Main Notions Bridge Lemma  rows Rows F of one b3f4254b57ad
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows Rows F of one b3f4254b57ad construction uses the P2 M Formalism Main Notions Bridge Lemma  rows Rows F of one b3f4254b57ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsAll.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsAll.lean#L17-L19

import Definitions.hex_cc.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsKB
import Definitions.hex_18.hex_e8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsAll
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

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_RowsF_of_one_b3f4254b57ad (hAdm : VanishingOnXAndXPlus.AdmF Fm C1 X Y) (hAmp : rows_AmpF Fm C1) (hT : rows_TiesF Fm C1 X Y)
    (hOne : rows_OneF Fm C1 X Y) : RowsF Fm C1 X Y := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_RowsF_of_one» := P2M_Formalism_MainNotions_BridgeLemma__rows_RowsF_of_one_b3f4254b57ad
