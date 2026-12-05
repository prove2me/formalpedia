-- Prove2me | Theorems.hex_91.hex_16.Thm_GlobalTheory_TopInv_prod_det_add
-- name    : GlobalTheory.TopInv.prod_det_add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T19:17:24.393396+00:00
-- url     : https://prove2.me/theorems/9116bbc9-79a1-5e56-89e0-37998107b897
-- title:
--   Top Inv: prod det add
-- statement:
--   The Top Inv construction uses the prod det add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DatumPeriodicMulLatticeFinal.lean#L97-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DatumPeriodicMulLatticeFinal.lean#L97-L108

import Mathlib
import Definitions.hex_69.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_WeightedChainData
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeFinal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions
noncomputable section
open GlobalTheory GlobalTheory.TopInv
open Formalism.L2.Col.LocE Formalism.L2.Col.Loc
variable {E K : Type} [Field E] [NumberField E] [Field K]
variable {P : HeightOneSpectrum (𝓞 E)}
variable {q : ℕ}

theorem GlobalTheory.TopInv.prod_det_add (hq : (q : 𝓞 E) ∈ P.asIdeal) (hq0 : (q : E) ≠ 0) (χ : ℕ → (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) (r t j : ℕ)
    (M Z : ℕ → ℕ → E) (hZ : ∀ p p', IntAt P (Z p p' / q)) (hM : ∀ p p', p' < r + j * t → IntAt P (M p p')) :
    ∏ i ∈ Finset.range j, unitV (χ i) (Matrix.det (Matrix.of fun s s' : Fin t =>
        M (r + i * t + s.1) (r + i * t + s'.1) + Z (r + i * t + s.1) (r + i * t + s'.1))) =
      ∏ i ∈ Finset.range j, unitV (χ i) (Matrix.det (Matrix.of fun s s' : Fin t =>
        M (r + i * t + s.1) (r + i * t + s'.1))) := by sorry
