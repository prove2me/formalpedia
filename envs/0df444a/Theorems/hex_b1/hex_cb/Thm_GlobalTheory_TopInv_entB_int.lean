-- Prove2me | Theorems.hex_b1.hex_cb.Thm_GlobalTheory_TopInv_entB_int
-- name    : GlobalTheory.TopInv.entB_int
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:33:36.851542+00:00
-- url     : https://prove2.me/theorems/b1cb8281-534b-54d4-a4d8-2fb3c5526553
-- title:
--   Top Inv: ent B int
-- statement:
--   The Top Inv construction uses the ent B int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DatumPeriodicMulLatticeFinal.lean#L138-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DatumPeriodicMulLatticeFinal.lean#L138-L151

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

theorem GlobalTheory.TopInv.entB_int {n' n : ℕ} (k₀ : ℕ) (ex' ex : ℕ → ℕ) (z : HomE E (n' + 0) (n + 0))
    (hz : ∀ s l, IntAt P (z (Pi.single s 1) l / q)) (p p' : ℕ) : IntAt P (entB q k₀ 0 n' 0 n ex' ex z p p' / q) := by sorry
