-- Prove2me | Theorems.hex_75.hex_94.Thm_GlobalTheory_AdForm_DatumFour_char_brk
-- name    : GlobalTheory.AdForm.DatumFour.char_brk
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-11T05:52:36.952667+00:00
-- url     : https://prove2.me/theorems/75944252-b98b-5f3a-8864-bb8618fb66e6
-- title:
--   Datum Four: char brk
-- statement:
--   The Datum Four construction uses the char brk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FiniteFourierExpansionHalfSplitPlaces.lean#L63-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FiniteFourierExpansionHalfSplitPlaces.lean#L63-L75

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_08.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OmAtSmulRight
import Definitions.hex_5a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EventuallyFinEqOne
import Definitions.hex_40.hex_28.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_DifferentiableOfChar
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_2e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaSupportInDivLattice
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_8c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergOperatorFinitePartLatticeVacuumSign
import Definitions.hex_66.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIsometrySignFirst
import Definitions.hex_f8.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StdCharSymplecticHalfPeriodLatticeEqOne
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_48.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulMemLatO
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_1a.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IdempotentHalfMemCompletedHomLatticeIffLocal
import Definitions.hex_45.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemPerOInfHalfAO
import Definitions.hex_24.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HomAtIffLocPPerO
import Definitions.hex_15.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjPNotMemOfIdemSum
import Definitions.hex_13.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExpTraceEqBrk
import Definitions.hex_77.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NoConjOfIdemSum
import Definitions.hex_8e.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BrkSumRepsOrth
import Definitions.hex_06.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CardRepsEq
import Definitions.hex_6a.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FiniteFourierExpansionHalfSplitPlaces
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.L2.Ker Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdForm GlobalTheory.AdForm.DatumFour

theorem GlobalTheory.AdForm.DatumFour.char_brk {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {S T : HSp D} {δ : ℂ} {sc : ℝ} (hP : StdPair θ S T δ sc ψ)
    {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
    (dS : IsSelfDualC S ΛS) (dT : IsSelfDualC T ΛT) {e : AE D} (he0 : infPart D e = 0) {k : ℕ} {t u : WO S T}
    (ht : IsHalf e t) (hu : u ∈ latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) fun _ => True)
    {M : Matrix (Fin T.rank) (Fin S.rank) D.host.E} (htM : t = GlobalTheory.LatVac.finTens 1 M + k • u)
    (y' : Formalism.L2.Col.HomE D.host.E S.rank T.rank)
    (hY : k • LinearMap.toMatrix' y' ∈ GlobalTheory.LatVac.latRat S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E))) :
    ψ (symplO S T t (eXm S T (cA D e) y')) = brk (HV sc) (embH (tauE D) δ y') (embH (tauE D) δ (Matrix.toLin' M)) := by sorry
