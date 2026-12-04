-- Prove2me | Theorems.hex_64.hex_e0.Thm_GlobalTheory_NL_QuoFree_dvd_pow_of_nonunit
-- name    : GlobalTheory.NL.QuoFree.dvd_pow_of_nonunit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T04:34:24.084748+00:00
-- url     : https://prove2.me/theorems/64e01635-a0f4-5356-8ace-725a97e60c06
-- title:
--   Quo Free: dvd pow of nonunit
-- statement:
--   The Quo Free construction uses the dvd pow of nonunit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachModuleInverseQuotientFreeFiniteCrystalline.lean#L108-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachModuleInverseQuotientFreeFiniteCrystalline.lean#L108-L116

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_73.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SaturatedAndIsogenyInvariant
import Definitions.hex_33.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionXQFrobenius
import Definitions.hex_4e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingsCyclotomic
import Definitions.hex_f8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GeomSumOneAddPrime
import Definitions.hex_b4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrComplete
import Definitions.hex_13.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachModuleInverseQuotientFreeFiniteCrystalline
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.QuoFree

theorem GlobalTheory.NL.QuoFree.dvd_pow_of_nonunit {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {c p : O} (hc : c ≠ 0) (hp : ¬ IsUnit p) : ∃ k : ℕ, c ∣ p ^ k := by sorry
