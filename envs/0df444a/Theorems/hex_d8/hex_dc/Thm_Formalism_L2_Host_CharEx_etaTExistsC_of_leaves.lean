-- Prove2me | Theorems.hex_d8.hex_dc.Thm_Formalism_L2_Host_CharEx_etaTExistsC_of_leaves
-- name    : Formalism.L2.Host.CharEx.etaTExistsC_of_leaves
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:15:55.992476+00:00
-- url     : https://prove2.me/theorems/d8dcb30a-4b59-5103-b4ec-fdd15f78e875
-- title:
--   Char Ex: eta TExists C of leaves
-- statement:
--   The Char Ex construction uses the eta TExists C of leaves property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/CharExCol.lean#L126-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/CharExCol.lean#L126-L156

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

theorem Formalism.L2.Host.CharEx.etaTExistsC_of_leaves (hD : DivExtC) (hO : OpenUnits X.E) (hI : InfChar (X.embC σ₀) (fun _ => (1 : ℤ)))
    (hF : EtaFinCheckC X) (hIn : EtaInfCheckC σ₀) (s0 : X.E) (h1 : GlobFormC X s0) (h2 : EtaRecFC σ₀)
    (h3 : EtaSqrtDC σ₀ s0) : ∃ χ : HChar X.E, Col.IsEtaT X σ₀ χ := by sorry
