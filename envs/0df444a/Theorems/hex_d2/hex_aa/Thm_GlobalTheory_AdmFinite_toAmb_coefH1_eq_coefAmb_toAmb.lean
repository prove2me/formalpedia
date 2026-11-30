-- Prove2me | Theorems.hex_d2.hex_aa.Thm_GlobalTheory_AdmFinite_toAmb_coefH1_eq_coefAmb_toAmb
-- name    : GlobalTheory.AdmFinite.toAmb_coefH1_eq_coefAmb_toAmb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:13:13.844264+00:00
-- url     : https://prove2.me/theorems/d2aa13c5-006c-512c-8555-b6693bb50e6d
-- title:
--   Adm Finite: to Amb coef H1 eq coef Amb to Amb
-- statement:
--   The Adm Finite construction uses the to Amb coef H1 eq coef Amb to Amb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ToAmbCoefH1EqCoefAmbToAmb.lean#L152-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ToAmbCoefH1EqCoefAmbToAmb.lean#L152-L156

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_24.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodCoefficientRingPadicIntegersFinExt
import Definitions.hex_64.hex_a9.Def_BuildAid_D3
import Definitions.hex_aa.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ToAmbCoefH1EqCoefAmbToAmb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdmFinite
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open scoped LaurentSeries PowerSeries
open ReciprocityTheory.Def (Z1 B1 H1)
variable {G : Type} [Group G] [TopologicalSpace G] {LL O : Type} [Field LL] [CommRing O] [Algebra O LL]
    {V : Type} [AddCommGroup V] [Module LL V]
    [Module O V] [IsScalarTower O LL V] {ρ : Representation LL G V}
    [TopologicalSpace V] [ContinuousAdd V] [ContinuousConstSMul LL V]
    (L : Lattice (O := O) ρ) (χ : G →* Oˣ)

theorem GlobalTheory.AdmFinite.toAmb_coefH1_eq_coefAmb_toAmb {M : Type} [AddCommGroup M] [Module O M] (W : Representation O G M) {X X' : Type}
    [AddCommGroup X] [Module O X] [AddCommGroup X'] [Module O X'] (f : X →ₗ[O] X') (c : H1 (twCoef W χ X) ⊤) :
    toAmb (twCoef W χ X') (coefH1 W χ f c) = coefAmb χ W f (toAmb (twCoef W χ X) c) := by sorry
