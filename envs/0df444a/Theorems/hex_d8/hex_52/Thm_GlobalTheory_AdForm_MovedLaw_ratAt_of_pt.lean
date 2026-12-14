-- Prove2me | Theorems.hex_d8.hex_52.Thm_GlobalTheory_AdForm_MovedLaw_ratAt_of_pt
-- name    : GlobalTheory.AdForm.MovedLaw.ratAt_of_pt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:43:56.537023+00:00
-- url     : https://prove2.me/theorems/d8523748-c655-5f30-a3f2-dfc6693394ce
-- title:
--   Moved Law: rat At of pt
-- statement:
--   The Moved Law construction uses the rat At of pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FiniteDatumLawBetweenBasePointsMovedPoints.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FiniteDatumLawBetweenBasePointsMovedPoints.lean#L47-L49

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_49.hex_08.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevChiEqOne
import Definitions.hex_66.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChainMoveCharactersEqRhoUpToBase
import Definitions.hex_3c.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PolOfFnOfOne
import Definitions.hex_29.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalMoveClassRepIffLocalConditions
import Definitions.hex_bf.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CouplingCosetInFramesPreimageUnderLift
import Definitions.hex_39.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsPtOfOfRat
import Definitions.hex_5f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedCompAtDetIdl
import Definitions.hex_45.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FiniteDatumLawBetweenBasePointsMovedPoints
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.KJInf Formalism.L2.Ker
open GlobalTheory.SeeSaw GlobalTheory.Unf
noncomputable section
open GlobalTheory GlobalTheory.AdForm GlobalTheory.AdForm.MovedLaw
open Formalism.L2.DIV Formalism.L2.Col
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}

theorem GlobalTheory.AdForm.MovedLaw.ratAt_of_pt [StarRing E] {hc : Formalism.BasicNotions.CMData F E} {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))} {g : GL (Fin n) (AfE F E)}
    {p : DecoF E n ST SG Q} (h : IsPtOf hc g p) {P : HeightOneSpectrum (𝓞 E)} (hP : P ∈ Q) : g ∈ ratAt F n P := by sorry
