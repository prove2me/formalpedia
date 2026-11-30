-- Prove2me | Theorems.hex_62.hex_48.Thm_PositivityTheory_Xgn_GoodLatticeBaseChange_locFree_retract
-- name    : PositivityTheory.Xgn.GoodLatticeBaseChange.locFree_retract
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:56:44.491394+00:00
-- url     : https://prove2.me/theorems/62480a80-dabd-58dd-92fd-0bdb7b4a053c
-- title:
--   Good Lattice Base Change: loc Free retract
-- statement:
--   The Good Lattice Base Change construction uses the loc Free retract property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/FirstLatticeBaseChange.lean#L18-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/FirstLatticeBaseChange.lean#L18-L28

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_53.hex_67.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XDotdualBc
import Definitions.hex_a4.hex_c3.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSummandBc
import Definitions.hex_38.hex_d8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSummandOfQuot
import Definitions.hex_13.hex_dd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XGraphRestrictBc
import Definitions.hex_b0.hex_4c.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_FirstLatticeBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.GoodLatticeBaseChange
open PositivityTheory.Xgn.A_graph_restrict_bc PositivityTheory.Xgn.A_summand_of_quot
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (R : Subalgebra o Ω)

theorem PositivityTheory.Xgn.GoodLatticeBaseChange.locFree_retract {V W : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup W] [Module Ω W]
    {N r : ℕ} {L : AddSubgroup V} {A : AddSubgroup W} (hL : LocFree R N L)
    (hA : ∀ a ∈ R, ∀ e ∈ A, a • e ∈ A) (hr : Module.finrank Ω W = r)
    (j : W →ₗ[Ω] V) (π : V →ₗ[Ω] W) (h1 : ∀ w, π (j w) = w) (h2 : ∀ w ∈ A, j w ∈ L)
    (h3 : ∀ v ∈ L, π v ∈ A) : LocFree R r A := by sorry
