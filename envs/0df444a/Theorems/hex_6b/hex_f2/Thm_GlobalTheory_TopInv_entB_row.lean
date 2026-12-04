-- Prove2me | Theorems.hex_6b.hex_f2.Thm_GlobalTheory_TopInv_entB_row
-- name    : GlobalTheory.TopInv.entB_row
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:27:15.441157+00:00
-- url     : https://prove2.me/theorems/6bf288b9-e544-596f-b8ac-26be6319dd34
-- title:
--   Top Inv: ent B row
-- statement:
--   The Top Inv construction uses the ent B row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DatumPeriodicMulLatticeFinal.lean#L123-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DatumPeriodicMulLatticeFinal.lean#L123-L125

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

theorem GlobalTheory.TopInv.entB_row {n' c' n : ℕ} (k₀ : ℕ) (ex' ex : ℕ → ℕ) (x : HomE E (n' + c') (n + 0)) {p : ℕ} (p' : ℕ) (hp : ¬ p < n + 0) :
    entB q k₀ c' n' 0 n ex' ex x p p' = 0 := by sorry
