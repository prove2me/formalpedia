-- Prove2me | Theorems.hex_6c.hex_32.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CharacterValuation_muAt_eq_muAtT
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.CharacterValuation.muAt_eq_muAtT
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T10:57:38.403656+00:00
-- url     : https://prove2.me/theorems/6c32eebe-05b7-5905-93cd-4940157a0e02
-- title:
--   Character Valuation: mu At eq mu At T
-- statement:
--   The Character Valuation construction uses the mu At eq mu At T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/CharacterValuation.lean#L85-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/CharacterValuation.lean#L85-L91

import Mathlib
import Definitions.hex_27.hex_89.Def_Formalism_LocalToGlobal_Columns_ScaledRamifiedLattice
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_96.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_CharacterValuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.CharacterValuation
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions
variable {D : D7} (Z : Dat) (s : Seam D Z.X) (χ : TaylorLogMetric.IdE D → ℂ)
  (sel : HeightOneSpectrum (𝓞 Z.X.F) → HeightOneSpectrum (𝓞 Z.X.E)) {S : Set ℕ}
  (mu : Tup Z.X.F Z.X.E Z.X.K S) (cst : LocCst Z.X (rowSG Z.Pr sel mu))

theorem GlobalTheory.IndefiniteRowSideFullHecke.CharacterValuation.muAt_eq_muAtT (h : MuqTie Z.Ch sel mu cst) (i : ℕ) (hi : i < Z.R.m) :
    muAt Z.Ch sel mu cst i = muAtT Z.Ch sel mu cst i := by sorry
