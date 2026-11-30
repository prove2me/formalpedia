-- Prove2me | Theorems.hex_5e.hex_12.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LevelConstants_inf_inf_eq_of_inf_eq
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.LevelConstants.inf_inf_eq_of_inf_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T21:20:52.568733+00:00
-- url     : https://prove2.me/theorems/5e125d59-d4fd-5e25-b714-6e08742e87a0
-- title:
--   Level Constants: inf inf eq of inf eq
-- statement:
--   The Level Constants construction uses the inf inf eq of inf eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/WeakIdealLattices.lean#L100-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/WeakIdealLattices.lean#L100-L102

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_d0.hex_e7.Def_Formalism_WeaklyAdmissibleFiltrations_StatementTor
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_cf.hex_74.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_WeakIdealLattices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.LevelConstants
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.IndefiniteRowSideFullHecke.LevelConstants.inf_inf_eq_of_inf_eq {α : Type} [SemilatticeInf α] {a b c d : α} (h : a ⊓ c = a ⊓ d) :
    a ⊓ b ⊓ c = a ⊓ b ⊓ d := by sorry
