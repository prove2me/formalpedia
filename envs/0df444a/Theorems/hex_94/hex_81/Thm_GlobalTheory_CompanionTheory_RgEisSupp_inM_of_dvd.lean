-- Prove2me | Theorems.hex_94.hex_81.Thm_GlobalTheory_CompanionTheory_RgEisSupp_inM_of_dvd
-- name    : GlobalTheory.CompanionTheory.RgEisSupp.inM_of_dvd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:02:14.190738+00:00
-- url     : https://prove2.me/theorems/9481b238-8d04-57d2-b967-ce11c557b03c
-- title:
--   Rg Eis Supp: in M of dvd
-- statement:
--   The Rg Eis Supp construction uses the in M of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemStabOfInvCol.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemStabOfInvCol.lean#L12-L18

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

theorem GlobalTheory.CompanionTheory.RgEisSupp.inM_of_dvd {k : Type} [Field k] [NumberField k] {M N : ℕ} (h : M ∣ N)
    {x : FiniteAdeleRing (𝓞 k) k} (hx : InM N x) : InM M x := by sorry
