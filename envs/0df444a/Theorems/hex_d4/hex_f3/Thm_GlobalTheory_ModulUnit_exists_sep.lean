-- Prove2me | Theorems.hex_d4.hex_f3.Thm_GlobalTheory_ModulUnit_exists_sep
-- name    : GlobalTheory.ModulUnit.exists_sep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:23:05.030077+00:00
-- url     : https://prove2.me/theorems/d4f3a039-2d8d-5a34-b55a-ffdb031fb4c3
-- title:
--   Modul Unit: exists sep
-- statement:
--   The Modul Unit construction uses the exists sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FractionalIdealCompletionMulModulusOffExceptiona.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FractionalIdealCompletionMulModulusOffExceptiona.lean#L21-L25

import Mathlib
import Definitions.hex_f9.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BasePlaceNotMemChiGridBadPlaces
import Definitions.hex_f3.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LineLatAt
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_f5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FractionalIdealCompletionLocallyPrincipal
import Definitions.hex_3e.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitIdealCompletionAtPlaceEqIntegralAdelesAtPlac
import Definitions.hex_78.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TmulOneMemIntAt
import Definitions.hex_72.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InverseDifferentPowCompletionTrivialAtSplitPlace
import Definitions.hex_1a.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PeriodIdealZpowCompletionAdeleConjIff
import Definitions.hex_6f.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FractionalIdealCompletionMulModulusOffExceptiona
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_1d.hex_c4.Thm_Formalism_FourierDecayAlt_P_NFx3_exists_sep
import Theorems.hex_73.hex_18.Thm_Formalism_FourierDecayAlt_Q_LieAlgebraWeightVectors_exists_sep
import Theorems.hex_f5.hex_27.Thm_PI_SplitIntLoc_Proof_exists_sep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.ChiGrid
open scoped TensorProduct nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped Pointwise
open GlobalTheory GlobalTheory.ModulUnit
variable {D : D7}

theorem GlobalTheory.ModulUnit.exists_sep {v v' : GlobalTheory.FinPl.Pl D} (h : v' ≠ v) :
    ∃ t : 𝓞 D.host.F, t ∈ v'.asIdeal ∧ t ∉ v.asIdeal := by sorry
