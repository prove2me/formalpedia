-- Prove2me | Theorems.hex_6d.hex_d6.Thm_PositivityTheory_Rg_Rs_PrAdm_admissible_span_le
-- name    : PositivityTheory.Rg.Rs.PrAdm.admissible_span_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T21:14:17.779728+00:00
-- url     : https://prove2.me/theorems/6dd6a4e7-40bd-551f-ad6f-1b088e88e841
-- title:
--   Pr Adm: admissible span le
-- statement:
--   The Pr Adm construction uses the admissible span le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PPrAdm.lean#L58-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PPrAdm.lean#L58-L58

import Definitions.hex_71.hex_a7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_IsStableSquareIntegrableForms
import Definitions.hex_97.hex_e7.Def_Development_WeilBound_RepresentationTheoryGL_ConstantTermFiniteness_LieInvariants_InvariantOfLieOneLEqZero
import Definitions.hex_93.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StableLevelDecomposition
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_f3.hex_27.Def_GroundTheory_PAdicHodge_NormalizedTrace
import Definitions.hex_31.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PPrAdm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.CapOrth
  GlobalTheory.LevelTypeProj GlobalTheory.PRep GlobalTheory.CuspRep.LocEx
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.PrAdm
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N : ℕ}

theorem PositivityTheory.Rg.Rs.PrAdm.admissible_span_le (W : Submodule ℂ (Sm E N)) (ψ : Sm E N) : SupSpansPsiPart W ψ ≤ W := by sorry
