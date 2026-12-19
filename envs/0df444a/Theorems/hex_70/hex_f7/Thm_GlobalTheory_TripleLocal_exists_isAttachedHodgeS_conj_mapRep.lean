-- Prove2me | Theorems.hex_70.hex_f7.Thm_GlobalTheory_TripleLocal_exists_isAttachedHodgeS_conj_mapRep
-- name    : GlobalTheory.TripleLocal.exists_isAttachedHodgeS_conj_mapRep
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T13:38:23.024076+00:00
-- url     : https://prove2.me/theorems/70f7a09a-2839-58c7-9d45-a105443ae13c
-- title:
--   Triple Local: exists is Attached Hodge S conj map Rep
-- statement:
--   The Triple Local construction uses the exists is Attached Hodge S conj map Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/Triple.lean#L139-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/Triple.lean#L139-L151

import Definitions.hex_b4.hex_3e.Def_Development_DiscreteGroups_GlobalIrreducibility_DzBigDef
import Definitions.hex_e3.hex_22.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_IsPotCrysAtOfMono0
import Definitions.hex_e5.hex_aa.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_FrobDualOfTripleAttN
import Definitions.hex_98.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankOneCuspidalUnitaryCharEquivApplySymm
import Definitions.hex_e2.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyTrivialEverywhere
import Definitions.hex_4d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjOfFrobeniusMatch
import Definitions.hex_3b.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeneralAdmissibleOfIrreducibilityStmt
import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_Triple
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TripleLocal
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
open GlobalTheory.RowTie (WDTie)
open GlobalTheory.Pst GlobalTheory.GalOfCusp GlobalTheory.TripleGal
open GlobalTheory.TypeLeaf (FrobDense)
variable {D : D7} {T : WDTie D.nd D.naut} {i : D.ntw.Tw} {j : FractionRing (D.ntw.O0 i) →+* ℂ}
  {ρ : G D.host.E D.nd.Om →* GL (Fin D.R.r) (D.ntw.O0 i)} {π : D.naut.CG D.R.r} {s : ℝ}

theorem GlobalTheory.TripleLocal.exists_isAttachedHodgeS_conj_mapRep (hF : FrobDense D) (hG : UpperTheory.GalS.GalHodgeN D T) (hc : D.naut.csd π) (hr : RegAlgShift D.naut π s)
    (hρ : Continuous fun g => (ρ g : Matrix (Fin D.R.r) (Fin D.R.r) (D.ntw.O0 i)))
    (hM : FrobMatch D π (rd i j) ρ (s + (1 - (D.R.r : ℝ)) / 2))
    {φ : D.ntw.O0 i →+* Qbar (D.ntw.l i)} {ι : Qbar (D.ntw.l i) ≃+* ℂ} (hφ : Continuous φ)
    (hι : ∀ x, ι (φ x) = rd i j x) (hs : IsSSRep (mapRep φ ρ)) :
    ∃ r A, IsAttachedHodgeS D T ι π s r ∧ ∀ g, mapRep φ ρ g = A * r g * A⁻¹ := by sorry
