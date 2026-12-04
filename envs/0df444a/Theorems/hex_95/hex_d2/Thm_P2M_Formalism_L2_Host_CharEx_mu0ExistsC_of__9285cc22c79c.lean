-- Prove2me | Theorems.hex_95.hex_d2.Thm_P2M_Formalism_L2_Host_CharEx_mu0ExistsC_of__9285cc22c79c
-- name    : P2M_Formalism_L2_Host_CharEx_mu0ExistsC_of__9285cc22c79c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:18:57.057559+00:00
-- url     : https://prove2.me/theorems/95d26d31-605c-569c-a4a1-8406aa97045b
-- title:
--   P2 M Formalism L2 Host Char Ex mu0 Exists C of  9285cc22c79c: P2 M Formalism L2 Host Char Ex mu0 Exists C of  9285cc22c79c
-- statement:
--   The P2 M Formalism L2 Host Char Ex mu0 Exists C of  9285cc22c79c construction uses the P2 M Formalism L2 Host Char Ex mu0 Exists C of  9285cc22c79c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/CharExCol.lean#L163-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/CharExCol.lean#L163-L165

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

theorem P2M_Formalism_L2_Host_CharEx_mu0ExistsC_of__9285cc22c79c {Pr : Primes X} {m : ℕ} {Ch : Chars X Pr m} {e : X.Tau → ℚ} {j : Fin m} {Φ : Ideles X.E →* ℂˣ}
    (hq : MuZeroQuasiCharacterCondition σ₀ Ch e j Φ) : ∃ χ : HChar X.E, Col.IsMu0 Ch σ₀ e j χ := by sorry

alias «Formalism».«L2».«Host».«CharEx».«mu0ExistsC_of'» := P2M_Formalism_L2_Host_CharEx_mu0ExistsC_of__9285cc22c79c
