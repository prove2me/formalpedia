-- Prove2me | Theorems.hex_4e.hex_9c.Thm_GlobalTheory_FlatLocCompl_mem_pow_smul_top_iff
-- name    : GlobalTheory.FlatLocCompl.mem_pow_smul_top_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T19:40:40.471677+00:00
-- url     : https://prove2.me/theorems/4e9c2e5f-6ea5-5f8e-bd71-ad90160bab7d
-- title:
--   Flat Loc Compl: mem pow smul top iff
-- statement:
--   The Flat Loc Compl construction uses the mem pow smul top iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FlatOverProductPowerSeriesRing.lean#L8-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FlatOverProductPowerSeriesRing.lean#L8-L16

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_e2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FlatOverProductPowerSeriesRing
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
open GlobalTheory GlobalTheory.FlatLocCompl

theorem GlobalTheory.FlatLocCompl.mem_pow_smul_top_iff {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (r : R) (k : ℕ) (z : S) :
    z ∈ ((Ideal.span {r}) ^ k • ⊤ : Submodule R S) ↔ z ∈ Ideal.span {(algebraMap R S r) ^ k} := by sorry
