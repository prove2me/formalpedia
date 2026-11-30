-- Prove2me | Theorems.hex_9e.hex_73.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_OneF_of_d7c93b596edb
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_OneF_of_d7c93b596edb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:28:12.28939+00:00
-- url     : https://prove2.me/theorems/9e73bc23-ed68-5886-89b0-ef567bb81c1b
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows One F of d7c93b596edb: P2 M Formalism Main Notions Bridge Lemma  rows One F of d7c93b596edb
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows One F of d7c93b596edb construction uses the P2 M Formalism Main Notions Bridge Lemma  rows One F of d7c93b596edb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsOneF.lean#L110-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsOneF.lean#L110-L224

import Definitions.hex_ce.hex_be.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsOneE
import Definitions.hex_d8.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsNDF
import Definitions.hex_ae.hex_74.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsOneF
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

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_OneF_of_d7c93b596edb (hAdm : VanishingOnXAndXPlus.AdmF Fm C1 X Y) (hAmp : FamilyAmplitudeBounds Fm C1) (hT : rows_TiesF Fm C1 X Y)
    (hTI : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x) (u u' : (Fm.D x i).what₂.Word), wordPairTermInjective (X x hx i) (Y x hx i u u'))
    (hBL : ∀ x (i : Fm.Ix x) (u u' : (Fm.D x i).what₂.Word), wordPairBetaLattice (Fm.D x i) u u') :
    rows_OneF Fm C1 X Y := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_OneF_of» := P2M_Formalism_MainNotions_BridgeLemma__rows_OneF_of_d7c93b596edb
