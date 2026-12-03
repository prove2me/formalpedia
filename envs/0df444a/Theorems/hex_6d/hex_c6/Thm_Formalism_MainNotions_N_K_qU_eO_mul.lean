-- Prove2me | Theorems.hex_6d.hex_c6.Thm_Formalism_MainNotions_N_K_qU_eO_mul
-- name    : Formalism.MainNotions.N.K.qU_eO_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T18:38:04.667916+00:00
-- url     : https://prove2.me/theorems/6dc6994b-cc44-5005-a292-49b485223ec7
-- title:
--   K: q U e O mul
-- statement:
--   The K construction uses the q U e O mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/HigherColumnInvariantsBound.lean#L23-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/HigherColumnInvariantsBound.lean#L23-L33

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

theorem Formalism.MainNotions.N.K.qU_eO_mul {e : ℕ} (he : e ≠ 0) (x : ℕ∞) : qU e ((e : ℕ∞) * x) = (x.toNat : ℚ) := by sorry
