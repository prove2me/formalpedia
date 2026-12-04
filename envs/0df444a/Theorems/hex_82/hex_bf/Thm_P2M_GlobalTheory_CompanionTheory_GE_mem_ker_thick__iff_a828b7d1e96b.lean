-- Prove2me | Theorems.hex_82.hex_bf.Thm_P2M_GlobalTheory_CompanionTheory_GE_mem_ker_thick__iff_a828b7d1e96b
-- name    : P2M_GlobalTheory_CompanionTheory_GE_mem_ker_thick__iff_a828b7d1e96b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:42:39.099183+00:00
-- url     : https://prove2.me/theorems/82bfbd5d-4b65-5379-b134-4cd4eb292f91
-- title:
--   P2 M Global Theory Companion Theory GE mem ker thick  iff a828b7d1e96b: P2 M Global Theory Companion Theory GE mem ker thick  iff a828b7d1e96b
-- statement:
--   The P2 M Global Theory Companion Theory GE mem ker thick  iff a828b7d1e96b construction uses the P2 M Global Theory Companion Theory GE mem ker thick  iff a828b7d1e96b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThickeningSectionHomogeneousForm.lean#L19-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThickeningSectionHomogeneousForm.lean#L19-L29

import Mathlib
import Definitions.hex_ae.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VanIdealHomog
import Definitions.hex_25.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningSectionHomogeneousForm
import Theorems.hex_08.hex_25.Thm_GlobalTheory_ProjSpace_isAffineOpen_chart
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out MvPolynomial GlobalTheory.CompanionTheory.GE
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (PSpace Sp spMap)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE

theorem P2M_GlobalTheory_CompanionTheory_GE_mem_ker_thick__iff_a828b7d1e96b {R : Type} [CommRing R] (I : Ideal R) (N e : ℕ) (k : Fin (N + 1))
    (s : Γ(PSpace R N, GlobalTheory.ProjSpace.chart R N k)) :
    s ∈ (Scheme.Hom.ker (thickι R I N e)).ideal
        ⟨GlobalTheory.ProjSpace.chart R N k, GlobalTheory.ProjSpace.isAffineOpen_chart R N k⟩ ↔
      ((GlobalTheory.ProjSpace.baseChange N (Ideal.Quotient.mk (I ^ (e + 1)))).app
        (GlobalTheory.ProjSpace.chart R N k)).hom s = 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«GE».«mem_ker_thickι_iff» := P2M_GlobalTheory_CompanionTheory_GE_mem_ker_thick__iff_a828b7d1e96b
