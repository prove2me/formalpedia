-- Prove2me | Theorems.hex_86.hex_95.Thm_GlobalTheory_MuLift_mu_eq_prod
-- name    : GlobalTheory.MuLift.mu_eq_prod
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:53:28.830695+00:00
-- url     : https://prove2.me/theorems/86958159-cdb8-5a6d-ae98-50a6d081b258
-- title:
--   Mu Lift: mu eq prod
-- statement:
--   The Mu Lift construction uses the mu eq prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TameOnBaseCharacter.lean#L125-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TameOnBaseCharacter.lean#L125-L147

import Mathlib
import Definitions.hex_a7.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasWitness
import Definitions.hex_01.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateCharacterOnLifts
import Definitions.hex_d2.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentSumAuxiliaryPlaces
import Definitions.hex_91.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypePlacesNotPairwiseConjugate
import Definitions.hex_9c.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameHeckeIntegralUnitsEqResidueCharProduct
import Definitions.hex_e9.hex_29.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PlaceOverTypePrimeDividesOrConjugate
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_b1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameOnBaseCharacter
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MuLift
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
open Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj GlobalTheory.StepLaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
set_option maxHeartbeats 1000000

theorem GlobalTheory.MuLift.mu_eq_prod {V : HSp D} {χ : (AE D)ˣ →* Circle} {mu : GA D V → ℂ} (hV : MuVal V χ mu) {e : AE D}
    {P : Finset (Pl D.host.E)} (he : IsIdemSum e P) {c : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ} (hχ : TameOn χ e P c)
    {β : GL (Fin V.rank) (Formalism.IndefR.Lev.EAf D)} {k : GA D V} (hf : k ∈ GfC V) (hk : finE V k ∈ St β) :
    mu k = ∏ PP ∈ P, ((c PP (Matrix.GeneralLinearGroup.det (redFn β PP (finE V k))) : ℂˣ) : ℂ) := by sorry
