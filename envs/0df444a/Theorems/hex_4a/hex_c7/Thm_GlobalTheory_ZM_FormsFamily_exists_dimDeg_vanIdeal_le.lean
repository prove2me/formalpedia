-- Prove2me | Theorems.hex_4a.hex_c7.Thm_GlobalTheory_ZM_FormsFamily_exists_dimDeg_vanIdeal_le
-- name    : GlobalTheory.ZM.FormsFamily.exists_dimDeg_vanIdeal_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:34:00.547136+00:00
-- url     : https://prove2.me/theorems/4ac715ff-c019-40fa-9f91-d1ec9bfbefc5
-- title:
--   Forms Family: exists dim Deg van Ideal le
-- statement:
--   The Forms Family construction uses the exists dim Deg van Ideal le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/EvalEqZeroOfMemVanIdeal.lean#L230-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/EvalEqZeroOfMemVanIdeal.lean#L230-L248

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_a7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjectiveCokerOfIsLocallyConstantFinrankRange
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EvalEqZeroOfMemVanIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Module
open Function (Injective)
open scoped TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.FormsFamily
variable {R σ Hh : Type} [CommRing R]

theorem GlobalTheory.ZM.FormsFamily.exists_dimDeg_vanIdeal_le [Finite σ] [Finite Hh] (d : ℕ) (p : Hh → σ → R)
    (K : Type) [Field K] (x : R →+* K) :
    ∃ f : R, x f ≠ 0 ∧ ∀ (L : Type) [Field L] (y : R →+* L), y f ≠ 0 →
      dimDeg (vanIdeal d fun h i => y (p h i)) d ≤ dimDeg (vanIdeal d fun h i => x (p h i)) d := by sorry
