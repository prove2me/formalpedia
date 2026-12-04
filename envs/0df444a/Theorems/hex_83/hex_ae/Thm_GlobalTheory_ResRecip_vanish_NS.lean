-- Prove2me | Theorems.hex_83.hex_ae.Thm_GlobalTheory_ResRecip_vanish_NS
-- name    : GlobalTheory.ResRecip.vanish_NS
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:32:01.93802+00:00
-- url     : https://prove2.me/theorems/83ae1032-20e7-5160-803d-f2e0c5df8f0f
-- title:
--   Res Recip: vanish NS
-- statement:
--   The Res Recip construction uses the vanish NS property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ReciprocityAuxiliaryPlacesSecondHalf.lean#L307-L316
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ReciprocityAuxiliaryPlacesSecondHalf.lean#L307-L316

import Mathlib
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_d4.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAlgebraMapPadicInt
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_16.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TamePairingStatement
import Definitions.hex_84.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvCupPairingOfInvCupCharactersStatement
import Definitions.hex_f1.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumInvEqZeroOfUnramifiedCocycleStatement
import Definitions.hex_94.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CocycleUnramifiedOutsideVanishOnKernelStatement
import Definitions.hex_e5.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ActsTriviallyResidualOfComplexConjugateStatement
import Definitions.hex_da.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalCupPairingReducedCocyclesStatement
import Definitions.hex_11.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReciprocityAuxiliaryPlacesSecondHalf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
  GlobalTheory.Published.PoitouTate GlobalTheory.ResSel GlobalTheory.PrimeToInertia GlobalTheory.TwistDet GlobalTheory.AntiRamConj
open GlobalTheory GlobalTheory.ResRecip
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N} {i : X.Tw} {s : X.Sig i}
  {K : Type} [Field K] [Algebra (X.O0 i) K] [TopologicalSpace K] [DiscreteTopology K]
  {ρ : GE N →* GL (Fin D.R.r) (X.O0 i)}

theorem GlobalTheory.ResRecip.vanish_NS {bkP : BKPh X} (h : GalHyp bkP i s) (hK : IsRes i K) (hρ : ρ = Tgl i s ∨ IsDual i s ρ)
    {Q : Finset (PlE D.host)} {x : Z1 (red i K ρ)} (hx : cl x ∈ selOn bkP i ρ (1 : GE N →* Kˣ) K Q)
    {S : Set (PlE D.host)} (hS : ∀ v ∉ S, v ∉ placesOver D.host.E (X.l i) ∧ v ∉ Spl (X := X) i ∧ v ∉ Q) :
    ∀ n ∈ NS N.Om S, x.1 n = 0 ∧ ∀ m, red i K ρ n m = m := by sorry
