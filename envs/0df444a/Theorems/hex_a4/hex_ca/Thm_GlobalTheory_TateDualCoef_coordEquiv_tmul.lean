-- Prove2me | Theorems.hex_a4.hex_ca.Thm_GlobalTheory_TateDualCoef_coordEquiv_tmul
-- name    : GlobalTheory.TateDualCoef.coordEquiv_tmul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T18:07:19.980396+00:00
-- url     : https://prove2.me/theorems/a4ca6c1b-d103-5ec8-93ce-cf6c09e4bf0f
-- title:
--   Tate Dual Coef: coord Equiv tmul
-- statement:
--   The Tate Dual Coef construction uses the coord Equiv tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/H0TateDualNoInvariants.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/H0TateDualNoInvariants.lean#L20-L23

import Mathlib
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_54.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularOfExt
import Definitions.hex_fc.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_H0TateDualNoInvariants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.TateDualCoef
open GlobalTheory.IndefiniteRowSideFullHecke.NoLocalInvariantsRankParts TensorProduct
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (i : N.Loc)

theorem GlobalTheory.TateDualCoef.coordEquiv_tmul (f : Module.Dual (N.O i) (Fin R.r → N.O i)) (c : Kf N i) :
    coordEquiv N i (f ⊗ₜ c) = fun a => f (Pi.single a 1) • c := by sorry
