-- Prove2me | Theorems.hex_a1.hex_55.Thm_GlobalTheory_LagrFrame_exists_extend_one
-- name    : GlobalTheory.LagrFrame.exists_extend_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:42:02.933601+00:00
-- url     : https://prove2.me/theorems/a155f74f-0d91-5f94-b6fb-19b4cb1084fd
-- title:
--   Lagr Frame: exists extend one
-- statement:
--   The Lagr Frame construction uses the exists extend one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LagrangianCombinedIsotropic.lean#L91-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LagrangianCombinedIsotropic.lean#L91-L114

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatMatrixTranslationModulationIrreduc
import Definitions.hex_68.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianCombinedIsotropic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel
open scoped Matrix Topology
open GlobalTheory
open GlobalTheory.LagrFrame
variable {k : Type} [Field k] {κ : Type} [Fintype κ]

theorem GlobalTheory.LagrFrame.exists_extend_one {m : ℕ} (g : Fin m → (κ → k) × (κ → k)) (hg : LinearIndependent k g)
    (hi : Iso g) (hm : m < Fintype.card κ) :
    ∃ v, LinearIndependent k (Fin.snoc g v : Fin (m + 1) → _) ∧ Iso (Fin.snoc g v : Fin (m + 1) → _) := by sorry
