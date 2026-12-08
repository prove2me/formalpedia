-- Prove2me | Theorems.hex_c3.hex_c9.Thm_PositivityTheory_Rg_Rs_StrStepB_eq_zero_of_iso_twist
-- name    : PositivityTheory.Rg.Rs.StrStepB.eq_zero_of_iso_twist
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T02:16:08.522018+00:00
-- url     : https://prove2.me/theorems/c3c93a67-640c-5718-b864-f48cf149df35
-- title:
--   Str Step B: eq zero of iso twist
-- statement:
--   The Str Step B construction uses the eq zero of iso twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PStringStepB.lean#L70-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PStringStepB.lean#L70-L90

import Definitions.hex_c4.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_TwistedSlicesSquareIntegrable
import Definitions.hex_b1.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivSplitCentre
import Definitions.hex_8a.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__NotIsTemperedGLDetRepTwo_09eadfe22f830d76
import Definitions.hex_f9.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SatakeParametersOfTwist
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_3b.hex_ab.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PStringStepB
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.StrStepB
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem PositivityTheory.Rg.Rs.StrStepB.eq_zero_of_iso_twist {b : ℕ} (hb : 1 ≤ b) {ρ ρ' : CuspSub E b} (h : IsNormalised ρ) (h' : IsNormalised ρ')
    {c : ℂ} (e : ρ.Iso (ρ'.twist (GlobalTheory.CuspRep.Model.absC E c))) : c = 0 := by sorry
