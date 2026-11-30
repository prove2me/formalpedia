-- Prove2me | Theorems.hex_5c.hex_a9.Thm_Formalism_L2_Host_isFinIdele_diag
-- name    : Formalism.L2.Host.isFinIdele_diag
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:29:12.417611+00:00
-- url     : https://prove2.me/theorems/5ca98651-ce6d-4a05-8108-ef290892e343
-- title:
--   Host: is Fin Idele diag
-- statement:
--   The Host construction uses the is Fin Idele diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/CharRat.lean#L35-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/CharRat.lean#L35-L42

import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_59.hex_0f.Def_Formalism_LocalToGlobal_UnitaryNorms_CharRat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits

theorem Formalism.L2.Host.isFinIdele_diag {L : Type} [Field L] [NumberField L] (k : Lˣ) :
    IsFinIdele (diagUnits L k * (infDiag k)⁻¹) := by sorry
