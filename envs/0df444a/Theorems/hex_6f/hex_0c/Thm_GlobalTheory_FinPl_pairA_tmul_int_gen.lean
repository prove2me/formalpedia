-- Prove2me | Theorems.hex_6f.hex_0c.Thm_GlobalTheory_FinPl_pairA_tmul_int_gen
-- name    : GlobalTheory.FinPl.pairA_tmul_int_gen
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T21:06:22.094365+00:00
-- url     : https://prove2.me/theorems/6f0c209c-6c00-5826-b50a-e2baa59d1379
-- title:
--   Fin Pl: pair A tmul int gen
-- statement:
--   The Fin Pl construction uses the pair A tmul int gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LatticesAgreeAlmostEverywhere.lean#L77-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LatticesAgreeAlmostEverywhere.lean#L77-L85

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_2a.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticesAgreeAlmostEverywhere
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl
open IsDedekindDomain NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.FinPl
variable {D : D7}

theorem GlobalTheory.FinPl.pairA_tmul_int_gen {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] (d : ℤ) (hd : d ≠ 0)
    (α : Af F) (e : E) :
    pairA F 0 α ⊗ₜ[F] (1 * e) = pairA F 0 ((d : F)⁻¹ • α) ⊗ₜ[F] (1 * (d • e)) := by sorry
