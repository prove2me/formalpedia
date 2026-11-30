-- Prove2me | Theorems.hex_84.hex_d5.Thm_GlobalTheory_CompanionTheory_Jp_AltPf_exists_conj
-- name    : GlobalTheory.CompanionTheory.Jp.AltPf.exists_conj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:53:41.981602+00:00
-- url     : https://prove2.me/theorems/84d5b8fb-f71f-573f-9f10-7de03607c17f
-- title:
--   Alt Pf: exists conj
-- statement:
--   The Alt Pf construction uses the exists conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlternativeLocalComputationOfComponents.lean#L190-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlternativeLocalComputationOfComponents.lean#L190-L207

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

theorem GlobalTheory.CompanionTheory.Jp.AltPf.exists_conj {ϖ : O} {w : Lˣ} (hw : (w : L) = algebraMap O L ϖ) (y : Matrix (Fin n) (Fin n) O)
    (γ : GL (Ix n) O) (hγ : γ ∈ Gam2 (n := n) ϖ) :
    ∃ γ' : GL (Ix n) O, (inL γ' : GL (Ix n) L) =
      (nU ((w⁻¹ : Lˣ).1 • y.map (algebraMap O L)))⁻¹ * inL γ *
        nU ((w⁻¹ : Lˣ).1 • y.map (algebraMap O L)) := by sorry
