-- Prove2me | Theorems.hex_c9.hex_7b.Thm_GlobalTheory_HeckeEx_QFin_mulVec_mul
-- name    : GlobalTheory.HeckeEx.QFin.mulVec_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:29:50.807565+00:00
-- url     : https://prove2.me/theorems/c97bafd9-0ee7-5c08-b34f-4d65f42639fc
-- title:
--   QFin: mul Vec mul
-- statement:
--   The QFin construction uses the mul Vec mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FiniteClassesRationalIsometriesBoundedDenominato.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FiniteClassesRationalIsometriesBoundedDenominato.lean#L17-L20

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.HeckeEx.QFin.mulVec_mul (g h : GL (Fin r) E) (v : Fin r → E) :
    ((g * h : GL (Fin r) E) : Matrix (Fin r) (Fin r) E) *ᵥ v =
      (g : Matrix (Fin r) (Fin r) E) *ᵥ ((h : Matrix (Fin r) (Fin r) E) *ᵥ v) := by sorry
