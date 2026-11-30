-- Prove2me | Theorems.hex_83.hex_65.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_besselOf_B_colEl
-- name    : PositivityTheory.RgUd.Form.LeviSmoothness.besselOf.B_colEl
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:41:55.351272+00:00
-- url     : https://prove2.me/theorems/8365afc4-2320-5a41-b8bf-19a3e34f355d
-- title:
--   bessel Of: B col El
-- statement:
--   The bessel Of construction uses the B col El property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/SelfAdjointForms/BesselEstimates/ValLtOneOfNabs.lean#L107-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/SelfAdjointForms/BesselEstimates/ValLtOneOfNabs.lean#L107-L112

import Definitions.hex_db.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_FixK
import Definitions.hex_41.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_ColumnAlgebra_PiColElAdd
import Definitions.hex_fb.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormalizedAbsCharacterization
import Definitions.hex_86.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterAnnihilatorIntegerLatticeStatement
import Definitions.hex_e9.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsScaledNontrivialCharacterStatement
import Definitions.hex_d6.hex_b6.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_BesselEstimates_ValLtOneOfNabs
import Theorems.hex_48.hex_9e.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_alg_B_colEl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir ValuativeRel
open scoped Pointwise
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.LeviSmoothness PositivityTheory.RgUd.Form.LeviSmoothness.besselOf
open PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.ColumnElementGluing PositivityTheory.RgUd.Form.LeviSmoothness
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {ψ : AddChar k Circle} {m N : ℕ} {h : m + 2 ≤ N} {V : Type} [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ (GL (Fin N) k) V} {s : ℝ} {B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}

theorem PositivityTheory.RgUd.Form.LeviSmoothness.besselOf.B_colEl (hB : Lv ψ h π s B) (y : Fin (m + 1) → k) (a b : V) :
    B (π (colEl k m N h y) a) (π (colEl k m N h y) b) = B a b := by sorry
