-- Prove2me | Theorems.hex_bb.hex_30.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantsVanishing_letters_ne_zero
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.InvariantsVanishing.letters_ne_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:45:33.961405+00:00
-- url     : https://prove2.me/theorems/bb307299-0fe9-5482-acbf-a5409b43a252
-- title:
--   Invariants Vanishing: letters ne zero
-- statement:
--   The Invariants Vanishing construction uses the letters ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/InvariantsVanishing.lean#L63-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/InvariantsVanishing.lean#L63-L67

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_11.hex_53.Def_ReciprocityTheory_BasicDefinitions_AdRep
import Definitions.hex_98.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MkMemAdmissibleAtIffCocycle
import Definitions.hex_35.hex_c4.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_InvariantsVanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.InvariantsVanishing
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.AdmLoc
open ReciprocityTheory.Def (H2)

theorem GlobalTheory.IndefiniteRowSideFullHecke.InvariantsVanishing.letters_ne_zero {l : ℕ} [Fact l.Prime] {P : LocPrime l} {K LL : FinExt l} {n : ℕ}
    {emb : ZMod n → (↥(K0 K) →ₐ[ℚ_[l]] ↥LL.1)} {lam : ↥(OL LL)} (h : Standing P K LL emb lam) : n ≠ 0 := by sorry
