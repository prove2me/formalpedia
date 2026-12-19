-- Prove2me | Theorems.hex_8d.hex_15.Thm_GlobalTheory_T_traceForm_ne_zero_of_stable_line_irreducible
-- name    : GlobalTheory.T.traceForm_ne_zero_of_stable_line_irreducible
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T14:18:00.488319+00:00
-- url     : https://prove2.me/theorems/8d15f73e-ea85-56ad-a677-107f83dc3779
-- title:
--   T: trace Form ne zero of stable line irreducible
-- statement:
--   The T construction uses the trace Form ne zero of stable line irreducible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TraceFormNeZeroOfStableLineIrreducibleStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TraceFormNeZeroOfStableLineIrreducibleStatement.lean#L10-L11

import Mathlib
import Definitions.hex_30.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TraceFormNeZeroOfStableLineIrreducible
import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_29.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordConjOfCoord
import Definitions.hex_f4.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TraceFormNeZeroOfStableLineIrreducibleStatement
import Theorems.hex_1b.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx1_form
import Theorems.hex_9f.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx2_form
import Theorems.hex_c6.hex_b5.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_form
import Theorems.hex_ec.hex_c8.Thm_GlobalTheory_Degen_FormOnto_Rel_form
import Theorems.hex_4a.hex_60.Thm_GlobalTheory_Degen_FormalEmb_Rel_form
import Theorems.hex_64.hex_c5.Thm_GlobalTheory_FormCorr_Rel_form
import Theorems.hex_63.hex_9a.Thm_GlobalTheory_SymLin_Rep_form
import Theorems.hex_b0.hex_21.Thm_GlobalTheory_Unif_PolyStep_Rel_form

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open GlobalTheory.Sl2Ad
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.traceForm_ne_zero_of_stable_line_irreducible : ∀ {K : Type} [Field K] [CharZero K] {Γ : Type} [Group Γ] (ρ : Γ →* GL (Fin 2) K), IsIrr ρ → ∀ y : Fin 3 → K, y ≠ 0 → (∀ g, ∃ c : K, ad (ρ g) *ᵥ y = c • y) → form y y ≠ 0 := by sorry
