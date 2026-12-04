-- Prove2me | Theorems.hex_5a.hex_ab.Thm_GlobalTheory_HeckeEx_QFin_finite_reps
-- name    : GlobalTheory.HeckeEx.QFin.finite_reps
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:18:13.495673+00:00
-- url     : https://prove2.me/theorems/5aabd638-9c18-525f-97a1-d6c67eb14432
-- title:
--   QFin: finite reps
-- statement:
--   The QFin construction uses the finite reps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FiniteClassesRationalIsometriesBoundedDenominato.lean#L68-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FiniteClassesRationalIsometriesBoundedDenominato.lean#L68-L123

import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsCan
import Definitions.hex_91.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteClassesRationalIsometriesBoundedDenominato
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.HeckeEx
open GlobalTheory.Dict (castFr)
open GlobalTheory.FrameNorm (IsUnitFr)
open scoped Matrix
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeckeEx GlobalTheory.HeckeEx.QFin

theorem GlobalTheory.HeckeEx.QFin.finite_reps (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X X' : Data E r) (N : ℕ)
    (hN : 0 < N) : ∃ S : Finset (GL (Fin r) E), (∀ s ∈ S, QMatch X X' N s) ∧
      ∀ a, QMatch X X' N a → ∃ s ∈ S, ∃ b ∈ X'.Γ, a = b * s := by sorry
