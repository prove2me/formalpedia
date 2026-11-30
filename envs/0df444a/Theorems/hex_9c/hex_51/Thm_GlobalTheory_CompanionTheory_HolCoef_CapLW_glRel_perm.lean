-- Prove2me | Theorems.hex_9c.hex_51.Thm_GlobalTheory_CompanionTheory_HolCoef_CapLW_glRel_perm
-- name    : GlobalTheory.CompanionTheory.HolCoef.CapLW.glRel_perm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:00:43.906723+00:00
-- url     : https://prove2.me/theorems/9c518ea2-d5ce-5ef1-bc26-9de01b563437
-- title:
--   Cap LW: gl Rel perm
-- statement:
--   The Cap LW construction uses the gl Rel perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/WeylGroupActions/ExistsIsAlgebraicRatFuncFractionRingDedekind.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/WeylGroupActions/ExistsIsAlgebraicRatFuncFractionRingDedekind.lean#L17-L20

import Mathlib
import Definitions.hex_26.hex_de.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_WeylGroupActions_HasDerivAtExpReal
import Definitions.hex_ba.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorRepresentations
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_98.hex_7f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_WeylGroupActions_ExistsIsAlgebraicRatFuncFractionRingDedekind
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.FourierDecayAlt Formalism.QuantumDeterminants
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HolCoef GlobalTheory.CompanionTheory.HolCoef.CapLW
variable {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ}
omit [Algebra ℂ A]

theorem GlobalTheory.CompanionTheory.HolCoef.CapLW.glRel_perm {E : Fin n → Fin n → A} (hE : GlRel E) (σ : Equiv.Perm (Fin n)) :
    GlRel fun a b => E (σ a) (σ b) := by sorry
