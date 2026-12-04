-- Prove2me | Theorems.hex_69.hex_14.Thm_GlobalTheory_DefU_locPar_eq
-- name    : GlobalTheory.DefU.locPar_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:26:09.027734+00:00
-- url     : https://prove2.me/theorems/69141dcd-c717-5cc7-b8b0-b204e30b885b
-- title:
--   Def U: loc Par eq
-- statement:
--   The Def U construction uses the loc Par eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ContinuousMapPFin.lean#L583-L587
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ContinuousMapPFin.lean#L583-L587

import Mathlib
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_1e.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitAtOfIsSplitPl
import Definitions.hex_36.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivLocProdTriv
import Definitions.hex_b1.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSatAtConstOne
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions
open GlobalTheory GlobalTheory.DefU
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {LP : HeightOneSpectrum (𝓞 E) → Type}

theorem GlobalTheory.DefU.locPar_eq {rc : ∀ w m, SmIrr (GL (Fin m) (w.adicCompletion E)) → LP w} {w : HeightOneSpectrum (𝓞 E)}
    (hrc : ∀ σ σ' : SmIrr (GL (Fin n) (w.adicCompletion E)), Nonempty (σ.ρ.Equiv σ'.ρ) → rc w n σ = rc w n σ')
    {π : AU E n} {σ : SmIrr (GL (Fin n) (w.adicCompletion E))} (h : π.loc w = Quotient.mk _ σ) :
    locPar rc π w = rc w n σ := by sorry
