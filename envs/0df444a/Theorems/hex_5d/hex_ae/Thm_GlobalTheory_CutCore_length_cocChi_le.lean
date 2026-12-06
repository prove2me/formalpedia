-- Prove2me | Theorems.hex_5d.hex_ae.Thm_GlobalTheory_CutCore_length_cocChi_le
-- name    : GlobalTheory.CutCore.length_cocChi_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:24:34.971381+00:00
-- url     : https://prove2.me/theorems/5dae90e1-6dd6-5983-9a6b-29035c23a4e5
-- title:
--   Cut Core: length coc Chi le
-- statement:
--   The Cut Core construction uses the length coc Chi le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthQuotEqZeroIff.lean#L129-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthQuotEqZeroIff.lean#L129-L159

import Mathlib
import Definitions.hex_17.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LenCob
import Definitions.hex_3c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LenUnitQuotientPrimePowEqExponent
import Definitions.hex_76.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthGlobalCocyclesLeSumPlacesOverStatement
import Definitions.hex_cc.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientCocycleSpanRhoCharLeCocyclesStatement
import Definitions.hex_19.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthHeckeQuotientLeCocycleSpanDeterminantStatement
import Definitions.hex_5c.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCoboundariesAmongBlockCocyclesLeStatement
import Definitions.hex_82.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalisedGlobalCocyclesInLocalSpanStatement
import Definitions.hex_91.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ActDEqOfEqOne
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthEqInfKerAddMap
import Definitions.hex_b2.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaCocyclesCharBlockOtherTypePrimeStatement
import Definitions.hex_45.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthInertiaRestrictionCocyclesLeStatement
import Definitions.hex_fe.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCyclotomicBlockCocyclesLeShaStatement
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_b5.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IndexDvdClassNumber
import Definitions.hex_8c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCocyclesLeCoboundariesAddSelmerStatement
import Definitions.hex_f7.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalGlobalSelmer
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthQuotEqZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
open GlobalTheory GlobalTheory.CutCore
variable {D : D7} (i : D.nd.Loc)
variable (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i) (Xs : Set (D.nd.X i))
  (S : IdempotentChoiceData D.nd i)
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

theorem GlobalTheory.CutCore.length_cocChi_le (hA : GlobalTheory.Published.GlobalArtinReciprocity) (eχ : ℕ) (hr : GoodR D.nd i r) (hS : GoodCongruenceObjects D.nd r ρ π S) (hπ : π ∈ Xs)
    (hU : UnrOut i r Xs)
    (hSv : ∀ v ∈ D.nd.S i, (QuadAt i r Xs v ∧ IsUnit (D.nd.zeta i v - 1)) ∨ PolyAt i r Xs π v)
    (hQ : ∀ v ∈ D.nd.Q i, QuadAt i r Xs v) (c : Fin D.R.t)
    (hH : ∀ w (hw : w ∈ placesOver D.host.E (D.nd.l i)), HfChar i w hw)
    (hL : ∀ w (hw : w ∈ placesOver D.host.E (D.nd.l i)),
      LocBound i w hw r Xs (chiRatO D.nd i ((c : ℕ) + 1)) eχ) :
    Module.length (D.nd.O i) ↥(cocChi i r S Xs c) ≤
      (((placesOver D.host.E (D.nd.l i)).ncard * eχ : ℕ) : ℕ∞) * lenQ i ((D.nd.l i : ℕ) : D.nd.O i) +
        ((2 * lenQ i (del51 D.nd S S.π') + lenQ i ((D.nd.l i : ℕ) : D.nd.O i) *
            (if (c : ℕ) = 0 then ((padicValNat (D.nd.l i) (hE D.host) : ℕ) : ℕ∞)
              else Formalism.GaloisCohomology.shaLen (D.nd.ldat (D.nd.l i)) ((c : ℕ) : ℤ))) +
          ∑ q ∈ D.nd.Q i, lenQ i (D.nd.zeta i q - 1)) := by sorry
