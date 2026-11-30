-- Prove2me | Theorems.hex_62.hex_0d.Thm_PositivityTheory_RgUd_Form_U_Lift2_TrM_conj_derUnip
-- name    : PositivityTheory.RgUd.Form.U.Lift2.TrM.conj_derUnip
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:48:06.46606+00:00
-- url     : https://prove2.me/theorems/620d744d-d325-5800-a9ee-b5fa3e1b5c20
-- title:
--   Tr M: conj der Unip
-- statement:
--   The Tr M construction uses the conj der Unip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/SmoothColumnLifts/FinSumFinEquivSymmEq.lean#L345-L365
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/SmoothColumnLifts/FinSumFinEquivSymmEq.lean#L345-L365

import Definitions.hex_40.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_AvgData
import Definitions.hex_6a.hex_37.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_SmoothColumnLifts_FinSumFinEquivSymmEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir PositivityTheory.RgUd.Form
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Lift2 PositivityTheory.RgUd.Form.U.Lift2.TrM
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.RgUd.Form.U.Lift2.TrM.conj_derUnip (m N : ℕ) (h' : m + 1 ≤ N) (g : GL (Fin (m + 1)) k) (u : GL (Fin N) k)
    (hu : u ∈ derUnip k N (m + 2)) :
    blkAt k (m + 1) N h' g * u * (blkAt k (m + 1) N h' g)⁻¹ ∈ derUnip k N (m + 2) ∧
      ∀ r c : Fin N, m + 1 ≤ (r : ℕ) →
        ((blkAt k (m + 1) N h' g * u * (blkAt k (m + 1) N h' g)⁻¹ : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) r c =
          (u : Matrix (Fin N) (Fin N) k) r c := by sorry
