-- Prove2me | Theorems.hex_ae.hex_2e.Thm_GlobalTheory_ZM_FormsFamily_map_vanIdeal_of_ker
-- name    : GlobalTheory.ZM.FormsFamily.map_vanIdeal_of_ker
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:09:56.972148+00:00
-- url     : https://prove2.me/theorems/ae2eb5f4-b984-54ba-800c-0af9d59b8a52
-- title:
--   Forms Family: map van Ideal of ker
-- statement:
--   The Forms Family construction uses the map van Ideal of ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/EvalEqZeroOfMemVanIdeal.lean#L180-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/EvalEqZeroOfMemVanIdeal.lean#L180-L191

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

theorem GlobalTheory.ZM.FormsFamily.map_vanIdeal_of_ker [Finite Hh] (B : Type) [CommRing B] [Algebra R B] (d : ℕ) (p : Hh → σ → R)
    (h : (LinearMap.ker (ev d p)).baseChange B = LinearMap.ker ((ev d p).baseChange B)) :
    (vanIdeal d p).map (map (algebraMap R B)) = vanIdeal d fun h i => algebraMap R B (p h i) := by sorry
