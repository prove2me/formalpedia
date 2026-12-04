-- Prove2me | Theorems.hex_4c.hex_36.Thm_GlobalTheory_LastSteps_exists_split
-- name    : GlobalTheory.LastSteps.exists_split
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:45:44.94569+00:00
-- url     : https://prove2.me/theorems/4c362d4e-97ac-5e4b-923d-3c6a2fec988a
-- title:
--   Last Steps: exists split
-- statement:
--   The Last Steps construction uses the exists split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemZmuOfPowPred.lean#L516-L538
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemZmuOfPowPred.lean#L516-L538

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_9b.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_FourierColumnIndicator
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TopStep GlobalTheory.IndefiniteRowSideFullHecke.FourierColumnIndicator
noncomputable section
open GlobalTheory GlobalTheory.LastSteps
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}
  (ψ₀ : AddChar (𝓞 E ⧸ P.asIdeal) K) (χ : ℕ → (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ)

theorem GlobalTheory.LastSteps.exists_split {V : Type} {n : ℕ} (F : V → Sp E n → K) (h1 : ∀ x y, F x y ≠ 0 → (qOf P : E) • y ∈ stdAt E n P)
    (h2 : ∀ x y z, z ∈ stdAt E n P → F x (y + z) = F x y) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → Sp E n) (f : ι → Sp E n → K), (∀ i, ColFn P (f i)) ∧
      ∀ x y, F x y = ∑ i, F x (a i) * f i y := by sorry
