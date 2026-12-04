-- Prove2me | Theorems.hex_c9.hex_bd.Thm_CrossDiaZero_dniEquiv_te
-- name    : CrossDiaZero.dniEquiv_te
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:37:43.709716+00:00
-- url     : https://prove2.me/theorems/c9bd1201-5862-513c-aafd-9bff6b4af897
-- title:
--   Cross Dia Zero: dni Equiv te
-- statement:
--   The Cross Dia Zero construction uses the dni Equiv te property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CrossDiagonalMatching/DualSigmaApply.lean#L173-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CrossDiagonalMatching/DualSigmaApply.lean#L173-L189

import Definitions.hex_bb.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CrossDiagonalMatching_DnkLkLocP
import Definitions.hex_ec.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CrossDiagonalMatching_DualSigmaApply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CrossDiaZero
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0 Formalism.UG
open NumberField IsDedekindDomain Matrix
variable {D : D7} {u : D.what₂.Word}
set_option maxHeartbeats 2000000

theorem CrossDiaZero.dniEquiv_te (T : Forms0 D u) (v : (D.mem u).A.vT) (c c' : (D.mem u).C.cls 0) (g : GL (Fin (D.R.N 0)) D.host.E)
    (hL : mulLat (g : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.host.E) (clsCrd D u 0 (Nat.zero_le _) c) =
      clsCrd D u 0 (Nat.zero_le _) c')
    (hLd : mulLat (g : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.host.E) (Ld D u 0 (Nat.zero_le _) c) =
      Ld D u 0 (Nat.zero_le _) c')
    (z : ↥(Ld D u 0 (Nat.zero_le _) c)) (hz : (D.fm u).fv 0 v c (T.lv0.pr v c z) = 1)
    (hgz : (g : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.host.E) *ᵥ z.1 ∈ Ld D u 0 (Nat.zero_le _) c')
    (hz' : (D.fm u).fv 0 v c' (T.lv0.pr v c' ⟨_, hgz⟩) = 1) :
    dniEquiv T v c c' g hL hLd ((D.fm u).te 0 v c) = (D.fm u).te 0 v c' := by sorry
