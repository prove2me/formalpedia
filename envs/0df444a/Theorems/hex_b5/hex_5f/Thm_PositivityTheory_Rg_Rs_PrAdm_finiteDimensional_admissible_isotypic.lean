-- Prove2me | Theorems.hex_b5.hex_5f.Thm_PositivityTheory_Rg_Rs_PrAdm_finiteDimensional_admissible_isotypic
-- name    : PositivityTheory.Rg.Rs.PrAdm.finiteDimensional_admissible_isotypic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T21:12:10.794308+00:00
-- url     : https://prove2.me/theorems/b55f7e48-f42a-5909-9b9c-4d87bfe87daf
-- title:
--   Pr Adm: finite Dimensional admissible isotypic
-- statement:
--   The Pr Adm construction uses the finite Dimensional admissible isotypic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PPrAdm.lean#L67-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PPrAdm.lean#L67-L74

import Definitions.hex_71.hex_a7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_IsStableSquareIntegrableForms
import Definitions.hex_97.hex_e7.Def_Development_WeilBound_RepresentationTheoryGL_ConstantTermFiniteness_LieInvariants_InvariantOfLieOneLEqZero
import Definitions.hex_93.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StableLevelDecomposition
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_f3.hex_27.Def_GroundTheory_PAdicHodge_NormalizedTrace
import Definitions.hex_31.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PPrAdm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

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

theorem PositivityTheory.Rg.Rs.PrAdm.finiteDimensional_admissible_isotypic {W : Submodule ℂ (Sm E N)} (hA : ∀ φ ∈ W, IsAutForm φ) {ψ : Sm E N} (hψ : IsAutForm ψ)
    {L : Subgroup (GL (Fin N) (Af E))} (hL : IsOpen (L : Set (GL (Fin N) (Af E)))) {U : Type} [AddCommGroup U]
    [Module ℂ U] [FiniteDimensional ℂ U] (ρ : Representation ℂ (Kinf E N) U) (hρ : GlobalTheory.Published.AutFin.IsContRep ρ) :
    FiniteDimensional ℂ (SupSpansPsiPart W ψ ⊓ typePart L ρ : Submodule ℂ (Sm E N)) := by sorry
