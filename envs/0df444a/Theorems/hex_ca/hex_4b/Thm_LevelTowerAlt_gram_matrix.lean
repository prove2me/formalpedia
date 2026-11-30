-- Prove2me | Theorems.hex_ca.hex_4b.Thm_LevelTowerAlt_gram_matrix
-- name    : LevelTowerAlt.gram_matrix
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:27:11.864586+00:00
-- url     : https://prove2.me/theorems/ca4b69dd-6a08-5b2e-ab49-98b4d364af2d
-- title:
--   Level Tower Alt: gram matrix
-- statement:
--   The Level Tower Alt construction uses the gram matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/FiniteOfTorsion.lean#L300-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/FiniteOfTorsion.lean#L300-L313

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_f5.hex_6f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_EmbEquivSymmApply
import Definitions.hex_5c.hex_98.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_FiniteOfTorsion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexConjugate ComplexOrder
noncomputable section
open LevelTowerAlt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
  {Ψ : Type} [Fintype Ψ] (R : RiemLat E g Λ)

theorem LevelTowerAlt.gram_matrix {r : ℕ} (u u' : Fin r → Fin g → ℂ) (A : Matrix (Fin r) (Fin r) ℂ)
    (h : ∀ b, u' b = ∑ a, A a b • u a) : (R.gram u').det.re = Complex.normSq A.det * (R.gram u).det.re := by sorry
