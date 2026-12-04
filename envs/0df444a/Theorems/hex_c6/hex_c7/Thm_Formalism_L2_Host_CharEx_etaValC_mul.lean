-- Prove2me | Theorems.hex_c6.hex_c7.Thm_Formalism_L2_Host_CharEx_etaValC_mul
-- name    : Formalism.L2.Host.CharEx.etaValC_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:15:59.60025+00:00
-- url     : https://prove2.me/theorems/c6c75164-9e57-5f05-917b-543e18dfb2e7
-- title:
--   Char Ex: eta Val C mul
-- statement:
--   The Char Ex construction uses the eta Val C mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/CharExCol.lean#L120-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/CharExCol.lean#L120-L124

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

theorem Formalism.L2.Host.CharEx.etaValC_mul (k l : X.Eˣ) : etaValC σ₀ (k * l) = etaValC σ₀ k * etaValC σ₀ l := by sorry
