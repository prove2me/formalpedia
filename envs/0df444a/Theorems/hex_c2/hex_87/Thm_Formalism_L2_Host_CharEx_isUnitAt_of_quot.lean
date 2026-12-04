-- Prove2me | Theorems.hex_c2.hex_87.Thm_Formalism_L2_Host_CharEx_isUnitAt_of_quot
-- name    : Formalism.L2.Host.CharEx.isUnitAt_of_quot
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:16:06.552917+00:00
-- url     : https://prove2.me/theorems/c2879b02-2a75-5515-8115-40ee236b0aac
-- title:
--   Char Ex: is Unit At of quot
-- statement:
--   The Char Ex construction uses the is Unit At of quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/CharExCol.lean#L64-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/CharExCol.lean#L64-L74

import Definitions.hex_25.hex_5d.Def_Formalism_LocalToGlobal_UnitaryNorms_CharExEta
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_07.hex_19.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CharExtend
import Definitions.hex_db.hex_30.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_IdeleUnitsOpen
import Definitions.hex_e4.hex_53.Def_Formalism_LocalToGlobal_UnitaryNorms_CharExCol
import Theorems.hex_d0.hex_b2.Thm_IdeleUnitsOpen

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
open Formalism.L2.Host.CharEx
open Formalism.L2.Col
variable {X : Fields} (σ₀ : X.K →+* ℂ)

theorem Formalism.L2.Host.CharEx.isUnitAt_of_quot {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)} {x : Lˣ} {y : 𝓞 L}
    {c : (𝓞 L ⧸ w.asIdeal)ˣ} (hx : (x : L) = (y : L)) (hc : (c : 𝓞 L ⧸ w.asIdeal) = Ideal.Quotient.mk w.asIdeal y) :
    IsUnitAt w (atFin w x) := by sorry
