-- Prove2me | Theorems.hex_7c.hex_48.Thm_GlobalTheory_AdmFinite_indep_cons
-- name    : GlobalTheory.AdmFinite.indep_cons
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:13:00.355377+00:00
-- url     : https://prove2.me/theorems/7c484dd9-9736-5192-95ff-89e04f32d0b3
-- title:
--   Adm Finite: indep cons
-- statement:
--   The Adm Finite construction uses the indep cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ToAmbCoefH1EqCoefAmbToAmb.lean#L55-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ToAmbCoefH1EqCoefAmbToAmb.lean#L55-L83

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
variable {O : Type} [CommRing O]

theorem GlobalTheory.AdmFinite.indep_cons [IsLocalRing O] {lam : O} (hl : Ideal.span {lam} = IsLocalRing.maximalIdeal O)
    {H : Type} [AddCommGroup H] [Module O H] {F C : Submodule O H} (h : IsCompl F C) {d : ℕ}
    (b : Module.Basis (Fin d) O F) (c : C ⊗[O] (O ⧸ Ideal.span {lam})) (hc : c ≠ 0) :
    IndepMod lam (Fin.cons (C.subtype.rTensor _ c) (fun a => (b a : H) ⊗ₜ[O] (1 : O ⧸ Ideal.span {lam})) :
      Fin (d + 1) → H ⊗[O] (O ⧸ Ideal.span {lam})) := by sorry
