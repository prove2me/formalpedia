-- Prove2me | Theorems.hex_5c.hex_5b.Thm_GlobalTheory_NearerNeighbour_exists_int_smul_mem
-- name    : GlobalTheory.NearerNeighbour.exists_int_smul_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:17:12.318002+00:00
-- url     : https://prove2.me/theorems/5c5b1cc5-ef14-559c-b4e0-250a11dcbdd2
-- title:
--   Nearer Neighbour: exists int smul mem
-- statement:
--   The Nearer Neighbour construction uses the exists int smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CardParitySignLengthOfEq.lean#L57-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CardParitySignLengthOfEq.lean#L57-L66

import Mathlib
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_43.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntSmulIntegral
import Definitions.hex_3a.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardParitySignLengthOfEq
import Theorems.hex_63.hex_85.Thm_Formalism_HN_DualPolygon_exists_int_smul_mem
import Theorems.hex_2a.hex_3e.Thm_GlobalTheory_IntegerScalarIntegral_exists_int_smul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.InertSign
open scoped BigOperators
open GlobalTheory GlobalTheory.NearerNeighbour

theorem GlobalTheory.NearerNeighbour.exists_int_smul_mem {K V : Type*} [Field K] [NumberField K] [AddCommGroup V] [Module K V]
    [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (L : Submodule (𝓞 K) V)
    (hL : Submodule.span K (L : Set V) = ⊤) (y : V) : ∃ m : ℤ, m ≠ 0 ∧ m • y ∈ L := by sorry
