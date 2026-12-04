-- Prove2me | Theorems.hex_7f.hex_e0.Thm_GlobalTheory_T_H0_coefRep_T2_subtype_eq_bot_of_noInv_matT
-- name    : GlobalTheory.T.H0_coefRep_T2_subtype_eq_bot_of_noInv_matT
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:16:36.509131+00:00
-- url     : https://prove2.me/theorems/7fe07b79-b8c3-5dac-b51b-c442982a2e7a
-- title:
--   T: H0 coef Rep T2 subtype eq bot of no Inv mat T
-- statement:
--   The T construction uses the H0 coef Rep T2 subtype eq bot of no Inv mat T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/H0TateDualNoInvariantsStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/H0TateDualNoInvariantsStatement.lean#L8-L9

import Mathlib
import Definitions.hex_fc.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_H0TateDualNoInvariants
import Mathlib
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_54.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularOfExt
import Definitions.hex_dd.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_H0TateDualNoInvariantsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.H0_coefRep_T2_subtype_eq_bot_of_noInv_matT : ∀ (R : Ranks) (H : Host R) (what₂ : Rows.Data R) (N : NData R H what₂) (i : N.Loc) (ρ : G H.E N.Om →* GL (Fin R.r) (N.O i)) (Dg : Subgroup (G H.E N.Om)), GlobalTheory.IndefiniteRowSideFullHecke.NoLocalInvariantsRankParts.NoInv Dg (GlobalTheory.IndefiniteRowSideFullHecke.NoLocalInvariantsRankParts.matT N i ρ) → H0 ((Formalism.MainNotions.N.coefRep (Formalism.MainNotions.N.Glob.T2 N i ρ) (Kf N i)).comp Dg.subtype) = ⊥ := by sorry
