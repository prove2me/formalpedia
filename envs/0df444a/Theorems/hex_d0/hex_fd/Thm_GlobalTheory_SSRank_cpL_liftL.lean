-- Prove2me | Theorems.hex_d0.hex_fd.Thm_GlobalTheory_SSRank_cpL_liftL
-- name    : GlobalTheory.SSRank.cpL_liftL
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T22:18:27.342521+00:00
-- url     : https://prove2.me/theorems/d0fdc3dc-841c-507f-a405-1a57b260047c
-- title:
--   SSRank: cp L lift L
-- statement:
--   The SSRank construction uses the cp L lift L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AbsIrreducibleConstituentRanksUniqueOfCharpoly.lean#L343-L350
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AbsIrreducibleConstituentRanksUniqueOfCharpoly.lean#L343-L350

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_5c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsIrreducibleConstituentRanksUniqueOfCharpoly
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SSRank
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial
attribute [instance] FRep.acg FRep.mod FRep.fd
variable {k : Type} [Field k] {Γ : Type} [Group Γ]

theorem GlobalTheory.SSRank.cpL_liftL : ∀ (L : List (Σ m : ℕ, Γ →* GL (Fin m) k)) (g : Γ),
    cpL (liftL L) g = (cpL L g).map (algebraMap k (AlgebraicClosure k))
  := by sorry
