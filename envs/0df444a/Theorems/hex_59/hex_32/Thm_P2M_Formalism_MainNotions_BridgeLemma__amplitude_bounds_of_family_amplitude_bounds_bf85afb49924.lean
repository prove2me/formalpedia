-- Prove2me | Theorems.hex_59.hex_32.Thm_P2M_Formalism_MainNotions_BridgeLemma__amplitude_bounds_of_family_amplitude_bounds_bf85afb49924
-- name    : P2M_Formalism_MainNotions_BridgeLemma__amplitude_bounds_of_family_amplitude_bounds_bf85afb49924
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:29:44.310134+00:00
-- url     : https://prove2.me/theorems/5932d5df-a15e-512d-a9b0-8c446cb1f1ee
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  amplitude bounds of family amplitude bounds bf85afb49924: P2 M Formalism Main Notions Bridge Lemma  amplitude bounds of family amplitude bounds bf85afb49924
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  amplitude bounds of family amplitude bounds bf85afb49924 construction uses the P2 M Formalism Main Notions Bridge Lemma  amplitude bounds of family amplitude bounds bf85afb49924 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsOneF.lean#L105-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsOneF.lean#L105-L108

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

theorem P2M_Formalism_MainNotions_BridgeLemma__amplitude_bounds_of_family_amplitude_bounds_bf85afb49924 (h : FamilyAmplitudeBounds Fm C1) : rows_AmpF Fm C1 := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«amplitude_bounds_of_family_amplitude_bounds» := P2M_Formalism_MainNotions_BridgeLemma__amplitude_bounds_of_family_amplitude_bounds_bf85afb49924
