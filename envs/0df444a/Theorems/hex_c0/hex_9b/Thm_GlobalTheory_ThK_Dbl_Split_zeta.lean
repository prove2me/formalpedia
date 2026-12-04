-- Prove2me | Theorems.hex_c0.hex_9b.Thm_GlobalTheory_ThK_Dbl_Split_zeta
-- name    : GlobalTheory.ThK.Dbl.Split.zeta
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:41:55.615583+00:00
-- url     : https://prove2.me/theorems/c09bb8f4-d646-5c5b-badf-c45fdbbb4eeb
-- title:
--   Split: zeta
-- statement:
--   The Split construction uses the zeta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/LocUnrSplitL.lean#L21-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/LocUnrSplitL.lean#L21-L62

import Mathlib
import Definitions.hex_47.hex_db.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IntegrandEqOnPiece
import Definitions.hex_ce.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LocalFieldUniformizerNormProperties
import Definitions.hex_8e.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GeneralLinearIntegralCompactOpen
import Definitions.hex_13.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MemIntegralGLIffIntegralUnitDet
import Definitions.hex_ec.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GeneralLinearUnimodularHaar
import Definitions.hex_9f.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IwasawaDecompositionUpperTriangular
import Definitions.hex_d7.hex_bb.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LocUnrSplitL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.CompanionTheory.QL
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Split
set_option hygiene false in
local notation "𝟙" => (1 : Matrix (Fin n) (Fin n) k)
set_option hygiene false in
local notation "𝟘" => (0 : Matrix (Fin n) (Fin n) k)
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {O : Subring k} {ϖ : kˣ}
  {nrm : AbsoluteValue k ℝ} {q n : ℕ}

theorem GlobalTheory.ThK.Dbl.Split.zeta (h : LF O (ϖ : k) nrm q) {A : kˣ →* ℂ} (hA : ∀ u : kˣ, nrm u = 1 → A u = 1)
    (hb : ∀ i < n, ‖A ϖ‖ * (q : ℝ) ^ i < 1) (κ : Measure (GL (Fin n) k)) [hκ : κ.IsMulLeftInvariant]
    (h1 : κ (GLint O n : Set (GL (Fin n) k)) = 1) :
    IntegrableOn (fun g => A (GeneralLinearGroup.det g)) (Mint O n) κ ∧
      ∫ g in Mint O n, A (GeneralLinearGroup.det g) ∂κ = ∏ i ∈ Finset.range n, (1 - A ϖ * (q : ℂ) ^ i)⁻¹ := by sorry
