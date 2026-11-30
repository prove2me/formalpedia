-- Prove2me | Theorems.hex_4d.hex_85.Thm_GlobalTheory_SgInf_IsomBound_herm_fam_mulVec
-- name    : GlobalTheory.SgInf.IsomBound.herm_fam_mulVec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:52:21.284134+00:00
-- url     : https://prove2.me/theorems/4d853721-23b4-57de-b351-c97bb45c7856
-- title:
--   Isom Bound: herm fam mul Vec
-- statement:
--   The Isom Bound construction uses the herm fam mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsometryOpNormBoundedByTwoFrames.lean#L105-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsometryOpNormBoundedByTwoFrames.lean#L105-L109

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_01.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RegularPosCompl
import Definitions.hex_29.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelRegionNormBound
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_4f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsometryOpNormBoundedByTwoFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.IsomBound
open GlobalTheory.SgInf.FrameBound
variable {n : ℕ} {ι : Type} [Fintype ι]

theorem GlobalTheory.SgInf.IsomBound.herm_fam_mulVec (H : Matrix (Fin n) (Fin n) ℂ) (c : ι → Fin n → ℂ) (x : ι → ℂ) (v : Fin n → ℂ) :
    herm H (fam c *ᵥ x) v = ∑ i, herm H (c i) v * x i := by sorry
