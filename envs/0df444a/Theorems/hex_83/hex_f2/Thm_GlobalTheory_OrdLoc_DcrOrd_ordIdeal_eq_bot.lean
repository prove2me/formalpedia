-- Prove2me | Theorems.hex_83.hex_f2.Thm_GlobalTheory_OrdLoc_DcrOrd_ordIdeal_eq_bot
-- name    : GlobalTheory.OrdLoc.DcrOrd.ordIdeal_eq_bot
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T07:20:28.236489+00:00
-- url     : https://prove2.me/theorems/83f25159-ec87-5891-86e7-5a975d27495a
-- title:
--   Dcr Ord: ord Ideal eq bot
-- statement:
--   The Dcr Ord construction uses the ord Ideal eq bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CrystallineOrdinaryIdeals/OrdIdealEqBotOfCrystallineDeformation.lean#L64-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CrystallineOrdinaryIdeals/OrdIdealEqBotOfCrystallineDeformation.lean#L64-L73

import Mathlib
import Definitions.hex_7a.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_Imports
import Definitions.hex_33.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsEps
import Definitions.hex_e8.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TriDiag
import Definitions.hex_8e.hex_da.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_OrdIdealEqBotOfCrystallineDeformation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Polynomial Topology
open GlobalTheory GlobalTheory.OrdLoc GlobalTheory.OrdLoc.DcrOrd
variable {O G : Type} [CommRing O] [Group G]

theorem GlobalTheory.OrdLoc.DcrOrd.ordIdeal_eq_bot {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsLocalRing O] [Algebra ℤ_[l] O]
    (D : Dat3 l O) {C : Type} [CommRing C] [Algebra O C] (r : GQ l →* GG 3 C) (h : Cond D.Ψ (Iq l) r) :
    GlobalTheory.OrdLoc.ordIdeal D r = ⊥ := by sorry
