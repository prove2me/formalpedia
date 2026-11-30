-- Prove2me | Theorems.hex_d6.hex_f2.Thm_GlobalTheory_HermNbr_perp_relIndex
-- name    : GlobalTheory.HermNbr.perp_relIndex
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:59:08.06344+00:00
-- url     : https://prove2.me/theorems/d6f21c3c-2612-45c3-8d33-3ecbc6765217
-- title:
--   Herm Nbr: perp rel Index
-- statement:
--   The Herm Nbr construction uses the perp rel Index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsUnitOfNotDvd.lean#L94-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsUnitOfNotDvd.lean#L94-L145

import Mathlib
import Definitions.hex_d3.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HfAlgSmulRight
import Definitions.hex_96.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitOfNotDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open GlobalTheory GlobalTheory.HermNbr
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K]
  [Algebra O K] [IsFractionRing O K] {r : ℕ}

theorem GlobalTheory.HermNbr.perp_relIndex (c : O ≃+* O) (cK : K ≃+* K)
    (hcK : ∀ x, cK (algebraMap O K x) = algebraMap O K (c x))
    {J : Matrix (Fin r) (Fin r) K} {ϖ : O} (hϖ : Irreducible ϖ)
    {L : Submodule O (Fin r → K)} (hSD : IsSD cK J L) {v : Fin r → K} (hv : v ∉ L)
    (hw : ϖ • v ∈ L) :
    (perp cK J L v).toAddSubgroup.relIndex L.toAddSubgroup =
      Nat.card (IsLocalRing.ResidueField O) := by sorry
