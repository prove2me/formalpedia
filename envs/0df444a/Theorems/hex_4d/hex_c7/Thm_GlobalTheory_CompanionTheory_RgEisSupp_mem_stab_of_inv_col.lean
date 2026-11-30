-- Prove2me | Theorems.hex_4d.hex_c7.Thm_GlobalTheory_CompanionTheory_RgEisSupp_mem_stab_of_inv_col
-- name    : GlobalTheory.CompanionTheory.RgEisSupp.mem_stab_of_inv_col
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:02:18.923301+00:00
-- url     : https://prove2.me/theorems/4dc7e10d-48a4-526e-8c2a-7a85faac772a
-- title:
--   Rg Eis Supp: mem stab of inv col
-- statement:
--   The Rg Eis Supp construction uses the mem stab of inv col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemStabOfInvCol.lean#L26-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemStabOfInvCol.lean#L26-L49

import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
import Definitions.hex_02.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemStabOfInvCol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Topology
open scoped NumberField.AdeleRing Nat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisSupp
open PositivityTheory.RgEis PositivityTheory.RgEis.TF

theorem GlobalTheory.CompanionTheory.RgEisSupp.mem_stab_of_inv_col {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : GL ι R) (i₀ : ι) (h : ∀ j, j ≠ i₀ → ((g⁻¹ : GL ι R) : Matrix ι ι R) j i₀ = 0) :
    g ∈ stab R ({i₀} : Set ι) := by sorry
