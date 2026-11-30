-- Prove2me | Theorems.hex_b9.hex_6a.Thm_GlobalTheory_CompanionTheory_Jp_AltPf_h_red
-- name    : GlobalTheory.CompanionTheory.Jp.AltPf.h_red
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:53:41.33613+00:00
-- url     : https://prove2.me/theorems/b96a0968-1077-5712-aeed-9182d3fd53d2
-- title:
--   Alt Pf: h red
-- statement:
--   The Alt Pf construction uses the h red property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlternativeLocalComputationOfComponents.lean#L115-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlternativeLocalComputationOfComponents.lean#L115-L132

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_e8.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlternativeLocalComputationOfComponents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp
open GlobalTheory.CompanionTheory.Jp.AltPf
variable {n : ℕ}
variable {O L : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field L] [Algebra O L]
  [IsFractionRing O L]

theorem GlobalTheory.CompanionTheory.Jp.AltPf.h_red (hIw : JpIw) (hHgt : JpHgt) [Fintype (IsLocalRing.ResidueField O)] {ϖ : O} (hϖ : Irreducible ϖ)
    {w : Lˣ} (hw : (w : L) = algebraMap O L ϖ) {nv : Lˣ →* ℝ≥0} (hnv : NvOK (O := O) nv w)
    {h : GL (Ix n) L → ℝ≥0} (hh : IsHgt (O := O) nv h) {ℓ : IsLocalRing.ResidueField O → O}
    (hℓ : ∀ a, IsLocalRing.residue O (ℓ a) = a) (κ : GL (Ix n) O)
    (hb : GL (Ix n) (IsLocalRing.ResidueField O)) (hr : IsRed (O := O) w κ hb)
    (Y : Matrix (Fin n) (Fin n) (IsLocalRing.ResidueField O)) :
    h (inL κ * nU ((w⁻¹ : Lˣ).1 • liftM (L := L) ℓ Y)) *
        (Fintype.card (IsLocalRing.ResidueField O) : ℝ≥0) ^ (2 * iD hb) =
      (Fintype.card (IsLocalRing.ResidueField O) : ℝ≥0) ^ (2 * iD (hb * nU Y)) := by sorry
