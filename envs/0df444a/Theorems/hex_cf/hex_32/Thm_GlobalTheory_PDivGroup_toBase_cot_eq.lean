-- Prove2me | Theorems.hex_cf.hex_32.Thm_GlobalTheory_PDivGroup_toBase_cot_eq
-- name    : GlobalTheory.PDivGroup.toBase_cot_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:39:04.605977+00:00
-- url     : https://prove2.me/theorems/cf3286d4-a7ba-55c5-99a1-5b5eeb39db75
-- title:
--   PDiv Group: to Base cot eq
-- statement:
--   The PDiv Group construction uses the to Base cot eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaBaseChangeFiniteProjectiveReflexive.lean#L97-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaBaseChangeFiniteProjectiveReflexive.lean#L97-L105

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_77.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DUnitMemRangeOfMemKerIdeal
import Definitions.hex_77.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaBaseChangeFiniteProjectiveReflexive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct
open GlobalTheory
open GlobalTheory.PDivGroup
open PDiv Coalgebra Bialgebra
variable {p : ℕ} {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R'] (G : PDivGroup p R)

theorem GlobalTheory.PDivGroup.toBase_cot_eq (n : ℕ) (v : Cot R (G.A n)) :
    ((G.toBase R').app n).cot v = G.cotBase n v := by sorry
