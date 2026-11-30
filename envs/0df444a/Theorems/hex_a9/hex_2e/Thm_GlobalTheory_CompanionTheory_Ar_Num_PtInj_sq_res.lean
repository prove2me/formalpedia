-- Prove2me | Theorems.hex_a9.hex_2e.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtInj_sq_res
-- name    : GlobalTheory.CompanionTheory.Ar.Num.PtInj.sq_res
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:58:18.287183+00:00
-- url     : https://prove2.me/theorems/a92ee0d2-75e3-5448-acd7-16cb8c30c4ca
-- title:
--   Pt Inj: sq res
-- statement:
--   The Pt Inj construction uses the sq res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ValMulLeOfCyclicKer.lean#L179-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ValMulLeOfCyclicKer.lean#L179-L187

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
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]

theorem GlobalTheory.CompanionTheory.Ar.Num.PtInj.sq_res {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (ψ : Y → X) (h0 : ψ 0 = 0)
    (M : Submodule R (X → C)) {g : X → C} (hg : g ∈ sqIdeal (augIdeal M)) :
    LinearMap.funLeft R C ψ g ∈ sqIdeal (augIdeal (M.map (LinearMap.funLeft R C ψ))) := by sorry
