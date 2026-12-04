-- Prove2me | Theorems.hex_c1.hex_db.Thm_GlobalTheory_JetDeg_weight_derW
-- name    : GlobalTheory.JetDeg.weight_derW
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T10:53:29.804347+00:00
-- url     : https://prove2.me/theorems/c1db4cdc-d112-5edf-9655-dcde4d1083c0
-- title:
--   Jet Deg: weight der W
-- statement:
--   The Jet Deg construction uses the weight der W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SubDSharpInDeg.lean#L94-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SubDSharpInDeg.lean#L94-L101

import Mathlib
import Definitions.hex_d1.hex_da.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SubstitutionAdjoint
import Definitions.hex_46.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SubDSharpInDeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.SubstitutionAdjoint
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.JetDeg
variable {K : Type} [Field K] {ι : Type} [DecidableEq ι] {a b : ℕ}
variable [Fintype ι]

theorem GlobalTheory.JetDeg.weight_derW (τ : ι) (μ : (ι × Fin b × Fin b) ⊕ DVar ι a b →₀ ℕ) :
    Finsupp.weight (derW a b τ) μ = ∑ β : Fin b, ∑ α : Fin a, μ (Sum.inr (τ, β, α)) := by sorry
