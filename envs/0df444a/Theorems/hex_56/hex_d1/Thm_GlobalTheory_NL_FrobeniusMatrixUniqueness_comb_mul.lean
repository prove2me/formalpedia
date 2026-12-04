-- Prove2me | Theorems.hex_56.hex_d1.Thm_GlobalTheory_NL_FrobeniusMatrixUniqueness_comb_mul
-- name    : GlobalTheory.NL.FrobeniusMatrixUniqueness.comb_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:50:49.456152+00:00
-- url     : https://prove2.me/theorems/56d1e9a3-7cea-593b-8fcd-7e6a6397d5e3
-- title:
--   Frobenius Matrix Uniqueness: comb mul
-- statement:
--   The Frobenius Matrix Uniqueness construction uses the comb mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachModuleUniquenessCharacterisation.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachModuleUniquenessCharacterisation.lean#L18-L23

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_7f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NBasisLoc
import Definitions.hex_33.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionXQFrobenius
import Definitions.hex_ae.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapConstantCoeffEqOne
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachFreeLatticeEqWachLatticeInvertXStatement
import Definitions.hex_b5.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachModuleUniquenessCharacterisation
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
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.FrobeniusMatrixUniqueness
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {r : ℕ}

theorem GlobalTheory.NL.FrobeniusMatrixUniqueness.comb_mul (b : Fin r → M) (P P' : Matrix (Fin r) (Fin r) R) (j : Fin r) :
    ∑ i, (P * P') i j • b i = ∑ k, P' k j • ∑ i, P i k • b i := by sorry
