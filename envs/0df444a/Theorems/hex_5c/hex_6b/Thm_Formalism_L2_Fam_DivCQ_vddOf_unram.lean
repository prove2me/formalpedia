-- Prove2me | Theorems.hex_5c.hex_6b.Thm_Formalism_L2_Fam_DivCQ_vddOf_unram
-- name    : Formalism.L2.Fam.DivCQ.vddOf_unram
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:30:02.386144+00:00
-- url     : https://prove2.me/theorems/5c6bb53d-bba1-559f-9bdb-5a5b332048cf
-- title:
--   Div CQ: vdd Of unram
-- statement:
--   The Div CQ construction uses the vdd Of unram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/RamifiedPrimesTrivialTuple.lean#L149-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/RamifiedPrimesTrivialTuple.lean#L149-L163

import Definitions.hex_6b.hex_1b.Def_Formalism_LocalToGlobal_UnitaryNorms_CharDiv
import Definitions.hex_70.hex_16.Def_Formalism_LocalToGlobal_UnitaryNorms_UnrAEPf
import Definitions.hex_29.hex_8e.Def_Formalism_LocalToGlobal_NumberFieldFamilies_RamifiedPrimesTrivialTuple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.DivCQ
open Formalism.BasicNotions Formalism.L2.Host
variable {D : D7} {C : CharFrame D} {nch : NChoice D}

theorem Formalism.L2.Fam.DivCQ.vddOf_unram (pr : ℕ → D.what₂.Tau → HeightOneSpectrum (𝓞 D.host.E)) (p τ) (hu : DV.UnramE D p) : vddOf pr p τ = 0 := by sorry
