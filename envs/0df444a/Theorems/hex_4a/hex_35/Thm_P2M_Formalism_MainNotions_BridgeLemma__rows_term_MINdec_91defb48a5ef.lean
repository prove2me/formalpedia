-- Prove2me | Theorems.hex_4a.hex_35.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_term_MINdec_91defb48a5ef
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_term_MINdec_91defb48a5ef
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:01:11.189025+00:00
-- url     : https://prove2.me/theorems/4a35014b-6646-58c6-b22e-7de162659f47
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows term MINdec 91defb48a5ef: P2 M Formalism Main Notions Bridge Lemma  rows term MINdec 91defb48a5ef
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows term MINdec 91defb48a5ef construction uses the P2 M Formalism Main Notions Bridge Lemma  rows term MINdec 91defb48a5ef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L430-L507
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L430-L507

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

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_term_MINdec_91defb48a5ef {C' Cl Cg cb Cu cT CT C0 A Cpr C C2 Ch CV δm : ℝ}
    (hH : Cnt.Hyp D large₂ u u' C' Cl Cg cb Cu cT CT C0 A)
    (hDEC : VanishingOnXAndXPlus.adm26 D large₂ C' Cl Cg cb Cu cT CT C0 A C1 Cpr C Ch δm) (ha : VanishingOnXAndXPlus.PlaneWaveLetters D)
    (hb : VanishingOnXAndXPlus.PlaneWaveIsometry D large₂ C' Cl Cg cb Cu cT CT C0)
    (hp : VanishingOnXAndXPlus.L2LossProductBound D large₂ C' Cl Cg cb Cu cT CT C0 A C C2 Ch)
    (hpp : VanishingOnXAndXPlus.AbsoluteLossProductBound D large₂ C' Cl Cg cb Cu cT CT C0 A C C2 Ch)
    (hV : VanishingOnXAndXPlus.TermVolumeSmallCellBound D large₂ X u u' C1 Y C' Cl Cg cb Cu cT CT C0 A CV) (hT : TermPtsTie X Y) (hCh : 0 ≤ Ch)
    (t : D.s.Term u u') (hG : D.s.Gterm t ≠ 0) (hrel : D.s.relevant t) (q : ℕ)
    (hq : (q : ℝ) ≤ Cpr * D.R.k * (D.R.m : ℝ) ^ 2) :
    wordPairGramNorm D u u' (termGramMatrix X t) * aT X t ^ 2 * rows_Kt Y t ^ (2 * D.R.k) * (Tr D u)⁻¹ ^ (D.R.k * D.R.f) /
        dimPi (hc := D.hcW) u ≤
      (HHZ D large₂.sc.b CV (termGramMatrix X t) ^ (CV * (D.R.rS : ℝ) ^ 2)) ^ 2 *
        (GamS D large₂ * sizeZ D large₂.sc.b Ch (termGramMatrix X t) ^ (C2 * (D.R.m : ℝ) ^ 2)) *
        (Real.exp (C2 * (D.R.m : ℝ) ^ 6 * D.R.f * Real.log large₂.sc.b) *
          sizeZ D large₂.sc.b Ch (termGramMatrix X t) ^ (C2 * (D.R.m : ℝ) ^ 4)) ^ 2 *
        (C / D.R.k) ^ (D.R.k * D.R.f) *
        sizeZ D large₂.sc.b Ch (termGramMatrix X t) ^ (-(2 * (q : ℝ) / ((D.R.rS : ℝ) + 1))) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_term_MINdec» := P2M_Formalism_MainNotions_BridgeLemma__rows_term_MINdec_91defb48a5ef
