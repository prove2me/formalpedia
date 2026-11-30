-- Prove2me | Theorems.hex_55.hex_13.Thm_P2M_Formalism_MainNotions_BridgeLemma__small_term_amplitude_le_03f274c49ebe
-- name    : P2M_Formalism_MainNotions_BridgeLemma__small_term_amplitude_le_03f274c49ebe
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:03:50.121537+00:00
-- url     : https://prove2.me/theorems/55130c9e-79c2-543d-8813-d00a99933622
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  small term amplitude le 03f274c49ebe: P2 M Formalism Main Notions Bridge Lemma  small term amplitude le 03f274c49ebe
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  small term amplitude le 03f274c49ebe construction uses the P2 M Formalism Main Notions Bridge Lemma  small term amplitude le 03f274c49ebe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsOneC.lean#L197-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsOneC.lean#L197-L224

import Definitions.hex_07.hex_1f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsND
import Definitions.hex_a1.hex_f8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsOneN
import Definitions.hex_36.hex_cf.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsOneA
import Definitions.hex_1d.hex_d8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsOneC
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
variable {C' Cl Cg cb Cu cT CT C0 A c Cpr Ca C2 Ch δ δm : ℝ} {q : ℕ}

theorem P2M_Formalism_MainNotions_BridgeLemma__small_term_amplitude_le_03f274c49ebe (h : rows_Hyps Y C' Cl Cg cb Cu cT CT C0 A c Cpr Ca C2 Ch δ δm q)
    (h7 : VanishingOnXAndXPlus.adm7 D large₂ C' Cl Cg cb Cu cT CT C0) (hδ2 : δ ≤ 1 / 2) (hδm0 : 0 ≤ δm) (hδm : δm ≤ 1 / 4) (hCa : 0 ≤ Ca)
    (hCak : (max Ca 1) ^ 3 ≤ D.R.k) (t : D.s.Term u u') (hG : D.s.Gterm t ≠ 0) (hrel : D.s.relevant t) (hsm : IsSmallTerm Y t) :
    aT X t / Real.sqrt (dimPi (hc := D.hcW) u) ≤ smallTermAmplitude D large₂ u u' c C2 Ch δ C0 q (termReducedGramMatrix Y h.hH h.hHH t) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«small_term_amplitude_le» := P2M_Formalism_MainNotions_BridgeLemma__small_term_amplitude_le_03f274c49ebe
