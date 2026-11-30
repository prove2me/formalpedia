-- Prove2me | Theorems.hex_74.hex_70.Thm_GlobalTheory_ZM_FormsFamily_map_vanIdeal_of_const
-- name    : GlobalTheory.ZM.FormsFamily.map_vanIdeal_of_const
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:10:07.574956+00:00
-- url     : https://prove2.me/theorems/7470f6dc-4179-5b36-a04b-1cb11a2f6a2a
-- title:
--   Forms Family: map van Ideal of const
-- statement:
--   The Forms Family construction uses the map van Ideal of const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/EvalEqZeroOfMemVanIdeal.lean#L250-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/EvalEqZeroOfMemVanIdeal.lean#L250-L263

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

theorem GlobalTheory.ZM.FormsFamily.map_vanIdeal_of_const [IsReduced R] [Finite σ] [Finite Hh] (d : ℕ) (p : Hh → σ → R) (ρ : ℚ)
    (h : ∀ (K : Type) [Field K] (x : R →+* K), (dimDeg (vanIdeal d fun h i => x (p h i)) d : ℚ) = ρ)
    (B : Type) [CommRing B] (x : R →+* B) :
    (vanIdeal d p).map (map x) = vanIdeal d fun h i => x (p h i) := by sorry
