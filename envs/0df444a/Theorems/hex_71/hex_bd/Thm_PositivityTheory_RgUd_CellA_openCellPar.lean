-- Prove2me | Theorems.hex_71.hex_bd.Thm_PositivityTheory_RgUd_CellA_openCellPar
-- name    : PositivityTheory.RgUd.CellA.openCellPar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:39:06.298783+00:00
-- url     : https://prove2.me/theorems/71bd632a-dcdb-5454-8a7b-229c799ee40c
-- title:
--   Cell A: open Cell Par
-- statement:
--   The Cell A construction uses the open Cell Par property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/OpenCellDecomposition/OpenCellUnipotents/ValuationLeOneOfNabsLt.lean#L38-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/OpenCellDecomposition/OpenCellUnipotents/ValuationLeOneOfNabsLt.lean#L38-L118

import Mathlib
import Definitions.hex_56.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellUnipotents_JTranslate
import Definitions.hex_27.hex_2a.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellUnipotents_Imports
import Definitions.hex_31.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellUnipotents_BlockIndexOfWeylShuffle
import Definitions.hex_28.hex_85.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellUnipotents_Bridge
import Definitions.hex_1f.hex_35.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellBlockShapes_OpenJ
import Definitions.hex_2a.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellBlockShapes_ValuationOneApplyLe
import Definitions.hex_6e.hex_04.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellUnipotents_MemUnipUTwo
import Definitions.hex_fb.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormalizedAbsCharacterization
import Definitions.hex_2e.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellUnipotents_ValuationLeOneOfNabsLt
import Theorems.hex_ea.hex_da.Thm_PositivityTheory_RgUd_CellA_hdd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.CompanionTheory.Rodier GlobalTheory.SplitWeil GroundTheory.Automorphic.Whittaker
open GroundTheory.Automorphic.GLnLocal ValuativeRel
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.CellA
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {r m : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
set_option maxHeartbeats 2000000

theorem PositivityTheory.RgUd.CellA.openCellPar (ψ : AddChar k Circle) (hψ : Continuous ψ)
    (ρ : Representation ℂ (Levi k fun a => Fin (dd r m a)) W) (hρ : IsSmooth ρ) (ω : kˣ →* ℂˣ)
    (hcent : ∀ (z : kˣ) (t : W), ρ (levZ k r m z) t = (ω z : ℂ) • t)
    (hv : ∃ v, v ∉ twKer ρ (unipM k (dd r m)) (whitM (dd r m) ψ)) (z : kˣ) (hz : nabs k z < 1) :
    ∃ F : IndSp (stdBlocks (dd r m) (hdd r m)) ρ,
      F ∉ twKer (parInd (stdBlocks (dd r m) (hdd r m)) ρ) (unipB k (Fin (r + m))) (whitChar ψ (r + m)) ∧
      ∀ i : ℕ, parInd (stdBlocks (dd r m) (hdd r m)) ρ (aDiag k (r + m) m (z ^ i)) F -
        (((Real.sqrt (nabs k z) : ℝ) : ℂ) ^ (i * m * r) * (ω z : ℂ) ^ i) • F ∈
          twKer (parInd (stdBlocks (dd r m) (hdd r m)) ρ) (unipB k (Fin (r + m))) (whitChar ψ (r + m)) := by sorry
