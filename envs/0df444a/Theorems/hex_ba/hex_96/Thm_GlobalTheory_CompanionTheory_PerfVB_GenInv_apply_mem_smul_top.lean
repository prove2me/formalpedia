-- Prove2me | Theorems.hex_ba.hex_96.Thm_GlobalTheory_CompanionTheory_PerfVB_GenInv_apply_mem_smul_top
-- name    : GlobalTheory.CompanionTheory.PerfVB.GenInv.apply_mem_smul_top
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T22:17:43.205402+00:00
-- url     : https://prove2.me/theorems/ba96d280-bb07-524e-bfff-54d4dba73b3a
-- title:
--   Gen Inv: apply mem smul top
-- statement:
--   The Gen Inv construction uses the apply mem smul top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GeneralizedInverseOfLiftLocal.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GeneralizedInverseOfLiftLocal.lean#L25-L29

import Mathlib
import Definitions.hex_78.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftSemiTmul
import Definitions.hex_2f.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftReductionZeroOfMaximalStatement
import Definitions.hex_e2.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeneralizedInverseOfLiftLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.PerfVB
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerfVB GlobalTheory.CompanionTheory.PerfVB.GenInv
variable {A : Type} [CommRing A] {M M' : Type} [AddCommGroup M] [Module A M]
  [AddCommGroup M'] [Module A M']

theorem GlobalTheory.CompanionTheory.PerfVB.GenInv.apply_mem_smul_top (f : M →ₗ[A] M') (I : Ideal A) {x : M}
    (hx : x ∈ I • (⊤ : Submodule A M)) : f x ∈ I • (⊤ : Submodule A M') := by sorry
