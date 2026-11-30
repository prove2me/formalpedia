-- Prove2me | Theorems.hex_5f.hex_02.Thm_PositivityTheory_Xgn_GoodLatticeBaseChange_af_bc
-- name    : PositivityTheory.Xgn.GoodLatticeBaseChange.af_bc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:47:47.491071+00:00
-- url     : https://prove2.me/theorems/5f0250bb-44ac-50cb-be4f-f78c32e57d81
-- title:
--   Good Lattice Base Change: af bc
-- statement:
--   The Good Lattice Base Change construction uses the af bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/FirstLatticeBaseChange.lean#L234-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/FirstLatticeBaseChange.lean#L234-L260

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
variable {o Ω C : Type} [CommRing o] [Field Ω] [Field C] [Algebra o Ω] [Algebra o C] [Algebra Ω C]
  (R : Subalgebra o Ω) (RC : Subalgebra o C)
variable {F : Type} [Zero F] [Fintype F] {n : ℕ}
variable {Sg : Type} {r s : Sg → ℕ} (D : LieLatticeData Ω F n Sg r s) (p : ℕ)

theorem PositivityTheory.Xgn.GoodLatticeBaseChange.af_bc [One F] (hR : ∀ a ∈ R, algebraMap Ω C a ∈ RC) (χ : F → Ω) (h0 : χ 0 = 0)
    (h1 : χ 1 = 1) (hS : Summand (D.l1 R p) (LinearMap.range (linMap n χ))) :
    (D.bc RC).af RC p (fun a => algebraMap Ω C (χ a)) = spanOver RC (bcMap Ω C _ '' D.af R p χ) := by sorry
