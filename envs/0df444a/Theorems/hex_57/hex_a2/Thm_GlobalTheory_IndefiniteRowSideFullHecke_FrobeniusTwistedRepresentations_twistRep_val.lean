-- Prove2me | Theorems.hex_57.hex_a2.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FrobeniusTwistedRepresentations_twistRep_val
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.FrobeniusTwistedRepresentations.twistRep_val
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T18:05:00.374936+00:00
-- url     : https://prove2.me/theorems/57a27fd2-bd25-555d-9fdd-25bc692cc31c
-- title:
--   Frobenius Twisted Representations: twist Rep val
-- statement:
--   The Frobenius Twisted Representations construction uses the twist Rep val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/FrobeniusRankParts.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/FrobeniusRankParts.lean#L25-L29

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_4f.hex_b3.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_FrobeniusRankParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.FrobeniusTwistedRepresentations
open Formalism.BasicNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
variable {Γ : Type} [Group Γ] {O : Type} [CommRing O] {a : ℕ}

theorem GlobalTheory.IndefiniteRowSideFullHecke.FrobeniusTwistedRepresentations.twistRep_val (ρ : Γ →* GL (Fin a) O) (ξ : Γ →* Oˣ) (g : Γ) :
    ((twistRep ρ ξ g : GL (Fin a) O) : Matrix (Fin a) (Fin a) O) =
      (ξ g : O) • ((ρ g : GL (Fin a) O) : Matrix (Fin a) (Fin a) O) := by sorry
