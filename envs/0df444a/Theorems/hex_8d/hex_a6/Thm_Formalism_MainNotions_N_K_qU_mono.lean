-- Prove2me | Theorems.hex_8d.hex_a6.Thm_Formalism_MainNotions_N_K_qU_mono
-- name    : Formalism.MainNotions.N.K.qU_mono
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T18:38:04.619809+00:00
-- url     : https://prove2.me/theorems/8da66da9-e3f3-5499-a3af-e7021daccf01
-- title:
--   K: q U mono
-- statement:
--   The K construction uses the q U mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/HigherColumnInvariantsBound.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/HigherColumnInvariantsBound.lean#L17-L21

import Definitions.hex_90.hex_e4.Def_Formalism_AdmissibleDesigns_NonemptyPl
import Definitions.hex_5c.hex_d5.Def_Formalism_AdmissibleDesigns_HigherColumnInvariantsBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Formalism.BasicNotions Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.MainNotions Formalism.MainNotions.N

theorem Formalism.MainNotions.N.K.qU_mono {e : ℕ} {x y : ℕ∞} (h : x ≤ y) (hy : y ≠ ⊤) : qU e x ≤ qU e y := by sorry
