-- Prove2me | Theorems.hex_c2.hex_a5.Thm_GlobalTheory_ZM_FormsFamily_map_cmp_ker_ev
-- name    : GlobalTheory.ZM.FormsFamily.map_cmp_ker_ev
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:09:56.316842+00:00
-- url     : https://prove2.me/theorems/c2a586f9-a216-5249-9b32-8f1f3cd4a62a
-- title:
--   Forms Family: map cmp ker ev
-- statement:
--   The Forms Family construction uses the map cmp ker ev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/EvalEqZeroOfMemVanIdeal.lean#L145-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/EvalEqZeroOfMemVanIdeal.lean#L145-L178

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

theorem GlobalTheory.ZM.FormsFamily.map_cmp_ker_ev [Finite Hh] (B : Type) [CommRing B] [Algebra R B] (d : ℕ) (p : Hh → σ → R) :
    (LinearMap.ker ((ev d p).baseChange B)).map (cmp B d) =
      homogeneousSubmodule σ B d ⊓ (vanIdeal d fun h i => algebraMap R B (p h i)).restrictScalars B := by sorry
