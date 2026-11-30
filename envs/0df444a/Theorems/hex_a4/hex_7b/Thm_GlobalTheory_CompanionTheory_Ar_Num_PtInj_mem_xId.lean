-- Prove2me | Theorems.hex_a4.hex_7b.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtInj_mem_xId
-- name    : GlobalTheory.CompanionTheory.Ar.Num.PtInj.mem_xId
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:58:15.46647+00:00
-- url     : https://prove2.me/theorems/a47baa3f-2485-558c-95e6-962de0d11d66
-- title:
--   Pt Inj: mem x Id
-- statement:
--   The Pt Inj construction uses the mem x Id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ValMulLeOfCyclicKer.lean#L378-L392
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ValMulLeOfCyclicKer.lean#L378-L392

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_23.hex_44.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderLatticeBaseStatement
import Definitions.hex_94.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HasFinColengthOfHasLen
import Definitions.hex_72.hex_d9.Def_ReciprocityTheory_DualLattices_HasLenCokerDet
import Definitions.hex_d8.hex_1a.Def_ReciprocityTheory_DualLattices_MemAugIdeal
import Definitions.hex_44.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ValMulLeOfCyclicKer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.GR ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.PtInj
variable {F : Type} [Field F] {n : ℕ}
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
variable {Sg : Type} {r s : Sg → ℕ} (D : LieLatticeData C F n Sg r s)

theorem GlobalTheory.CompanionTheory.Ar.Num.PtInj.mem_xId (χ₁ : F → C) (i : Fin n) (t : C) :
    t ∈ D.xId χ₁ i ↔ ∃ g ∈ D.M, ∀ x ∈ flagSub (Pi.basisFun F (Fin n)) ((i : ℕ) + 1),
      g x = t * χ₁ (x i) := by sorry
