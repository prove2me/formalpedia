-- Prove2me | Theorems.hex_7f.hex_72.Thm_GlobalTheory_StdMassBound_matEquiv_mem
-- name    : GlobalTheory.StdMassBound.matEquiv_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:22:22.854222+00:00
-- url     : https://prove2.me/theorems/7f729c8c-8f20-51f4-b12a-ef3df9990148
-- title:
--   Std Mass Bound: mat Equiv mem
-- statement:
--   The Std Mass Bound construction uses the mat Equiv mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianMassUpperBound.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianMassUpperBound.lean#L23-L28

import Mathlib
import Definitions.hex_02.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalDegreeLower
import Definitions.hex_84.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinsetSelfDualClassesRootDiscr
import Definitions.hex_e8.hex_1f.Def_Formalism_HermitianLattices_HermitianLatticesProofs_GenusBasic
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_7d.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianMassUpperBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH MeasureTheory NumberField IsDedekindDomain
open Formalism.MainNotions.StandardLattice (stdForm stdLat)
open Formalism.HermitianLatticesTheory (gmap isom genus)
open GlobalTheory
open GlobalTheory.StdMassBound
variable {E : Type} [Field E] [StarRing E] {n : ℕ}

theorem GlobalTheory.StdMassBound.matEquiv_mem (γ : Matrix (Fin n) (Fin n) E) (h : γ * γ.conjTranspose = 1) :
    matEquiv γ h ∈ isom (stdForm E n) := by sorry
