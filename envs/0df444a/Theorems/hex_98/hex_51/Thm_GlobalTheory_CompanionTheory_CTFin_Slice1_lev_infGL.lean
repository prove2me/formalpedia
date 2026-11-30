-- Prove2me | Theorems.hex_98.hex_51.Thm_GlobalTheory_CompanionTheory_CTFin_Slice1_lev_infGL
-- name    : GlobalTheory.CompanionTheory.CTFin.Slice1.lev_infGL
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:16:40.168125+00:00
-- url     : https://prove2.me/theorems/9851088b-aeae-5437-b95a-833c5b5b7fbe
-- title:
--   Slice1: lev inf GL
-- statement:
--   The Slice1 construction uses the lev inf GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CommuteRtOfMemZalg.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CommuteRtOfMemZalg.lean#L23-L28

import Mathlib
import Definitions.hex_30.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneMemGoodCT
import Definitions.hex_1f.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimCoefficientsFiniteDetermining
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_fb.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CommuteCapOfCommuteEop
import Definitions.hex_b8.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommuteRtOfMemZalg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CTFin GlobalTheory.CompanionTheory.CTFin.Slice1
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {r s : ℕ}

theorem GlobalTheory.CompanionTheory.CTFin.Slice1.lev_infGL (y₁ : GL (Fin r) (Cinf E)) (y₂ : GL (Fin s) (Cinf E)) :
    lev (Ad E) r s (infGL E r y₁, infGL E s y₂) = infGL E (r + s) (lev (Cinf E) r s (y₁, y₂)) := by sorry
