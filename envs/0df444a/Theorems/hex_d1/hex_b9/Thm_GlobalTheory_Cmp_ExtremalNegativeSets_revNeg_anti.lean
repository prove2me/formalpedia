-- Prove2me | Theorems.hex_d1.hex_b9.Thm_GlobalTheory_Cmp_ExtremalNegativeSets_revNeg_anti
-- name    : GlobalTheory.Cmp.ExtremalNegativeSets.revNeg_anti
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:07:28.888486+00:00
-- url     : https://prove2.me/theorems/d1b91a4e-1009-5538-bd66-04877a631cbd
-- title:
--   Extremal Negative Sets: rev Neg anti
-- statement:
--   The Extremal Negative Sets construction uses the rev Neg anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExtremalNegativeSets.lean#L22-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExtremalNegativeSets.lean#L22-L30

import Mathlib
import Definitions.hex_5e.hex_ae.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsChosenExtremalVector
import Definitions.hex_c7.hex_46.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_WeightFlagWeyl
import Definitions.hex_de.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExtremalNegativeSets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links Formalism.IndefR.FWT
open GlobalTheory.IndefiniteRowSideFullHecke.WeightFlagWeyl
open GlobalTheory GlobalTheory.Cmp GlobalTheory.Cmp.ExtremalNegativeSets
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.Cmp.ExtremalNegativeSets.revNeg_anti {a b : Fin n} (hab : a < b) (ha : ε a = false) (hb : ε b = false) :
    revNeg ε b < revNeg ε a := by sorry
