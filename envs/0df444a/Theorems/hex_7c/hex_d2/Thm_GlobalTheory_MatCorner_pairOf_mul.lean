-- Prove2me | Theorems.hex_7c.hex_d2.Thm_GlobalTheory_MatCorner_pairOf_mul
-- name    : GlobalTheory.MatCorner.pairOf_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:41:30.551124+00:00
-- url     : https://prove2.me/theorems/7cd2ec2a-03e5-53ce-8f74-4114c06fb601
-- title:
--   Mat Corner: pair Of mul
-- statement:
--   The Mat Corner construction uses the pair Of mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsRepMatrixCombinationKillingCharacters.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsRepMatrixCombinationKillingCharacters.lean#L15-L20

import Mathlib
import Definitions.hex_e6.hex_13.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstruction
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanRingCornerIdealModuleIff
import Definitions.hex_50.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRepMatrixCombinationKillingCharacters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices GlobalTheory.SpanRing
open GlobalTheory GlobalTheory.MatCorner
variable {Γ A : Type} [Group Γ] [CommRing A] {r : ℕ}

theorem GlobalTheory.MatCorner.pairOf_mul (ρ : Γ →* GL (Fin r) A) (χ : ℕ → (Γ →* Aˣ)) (g h : Γ) :
    pairOf ρ χ (g * h) = pairOf ρ χ g * pairOf ρ χ h := by sorry
