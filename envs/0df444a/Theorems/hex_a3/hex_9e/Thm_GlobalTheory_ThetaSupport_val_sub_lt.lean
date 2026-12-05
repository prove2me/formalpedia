-- Prove2me | Theorems.hex_a3.hex_9e.Thm_GlobalTheory_ThetaSupport_val_sub_lt
-- name    : GlobalTheory.ThetaSupport.val_sub_lt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:43:43.520073+00:00
-- url     : https://prove2.me/theorems/a39efa91-7498-5b34-ae0b-de424704ef14
-- title:
--   Theta Support: val sub lt
-- statement:
--   The Theta Support construction uses the val sub lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FockVectorsKilledHeisenbergAverageIsotropic.lean#L154-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FockVectorsKilledHeisenbergAverageIsotropic.lean#L154-L168

import Mathlib
import Definitions.hex_eb.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqTopOfTranslates
import Definitions.hex_55.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonvanishingFiniteDatumDefiniteLift
import Definitions.hex_6f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceAnnihilatorRelativelyCompact
import Definitions.hex_15.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCoordLatticeOfSelfDualFrame
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_14.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitFrameSelfDualLatticeCompletion
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlaceChartOfSplitIdempotent
import Definitions.hex_3d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInvariantForm
import Definitions.hex_84.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicCharacterFrequenciesAndConductorProduct
import Definitions.hex_4d.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnderEqOrSmulUnderEq
import Definitions.hex_11.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockVectorsKilledHeisenbergAverageIsotropic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DefLift
open GlobalTheory GlobalTheory.ThetaSupport
open GlobalTheory.IdemModTwo GlobalTheory.SplitHecke
variable {D : D7}
variable {v : HeightOneSpectrum (𝓞 D.host.F)} {e : AE D}
variable {π : AE D →+* Fv D.host.F v} {PP : Pl D.host.E}

theorem GlobalTheory.ThetaSupport.val_sub_lt (φ : Datum.EAf D →+* Fv D.host.F v)
    (hres : ∀ s : Formalism.L2.Herm.intAf D.host.F D.host.E, resS D.host.F PP s = 0 → Valued.v (φ s) < 1) {a b : ℕ} (hr : a ≤ b)
    {U : Matrix (Fin b) (Fin a) (Datum.EAf D)} (hU : IsIntM U) (hU' : topL a (redM PP U) = 1) (j i : Fin a) :
    Valued.v (U.map φ (Fin.castLE hr j) i - if j = i then 1 else 0) < 1 := by sorry
