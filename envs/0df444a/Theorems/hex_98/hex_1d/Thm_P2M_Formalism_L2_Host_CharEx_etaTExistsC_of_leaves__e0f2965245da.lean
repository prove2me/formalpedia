-- Prove2me | Theorems.hex_98.hex_1d.Thm_P2M_Formalism_L2_Host_CharEx_etaTExistsC_of_leaves__e0f2965245da
-- name    : P2M_Formalism_L2_Host_CharEx_etaTExistsC_of_leaves__e0f2965245da
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:18:47.430625+00:00
-- url     : https://prove2.me/theorems/981d20a5-906a-5c1f-9a2a-ce12d872b749
-- title:
--   P2 M Formalism L2 Host Char Ex eta TExists C of leaves  e0f2965245da: P2 M Formalism L2 Host Char Ex eta TExists C of leaves  e0f2965245da
-- statement:
--   The P2 M Formalism L2 Host Char Ex eta TExists C of leaves  e0f2965245da construction uses the P2 M Formalism L2 Host Char Ex eta TExists C of leaves  e0f2965245da property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/CharExCol.lean#L158-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/CharExCol.lean#L158-L161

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

theorem P2M_Formalism_L2_Host_CharEx_etaTExistsC_of_leaves__e0f2965245da (hI : InfChar (X.embC σ₀) (fun _ => (1 : ℤ)))
    (hF : EtaFinCheckC X) (hIn : EtaInfCheckC σ₀) (s0 : X.E) (h1 : GlobFormC X s0) (h2 : EtaRecFC σ₀)
    (h3 : EtaSqrtDC σ₀ s0) : ∃ χ : HChar X.E, Col.IsEtaT X σ₀ χ := by sorry

alias «Formalism».«L2».«Host».«CharEx».«etaTExistsC_of_leaves'» := P2M_Formalism_L2_Host_CharEx_etaTExistsC_of_leaves__e0f2965245da
