-- Prove2me | Theorems.hex_b1.hex_f7.Thm_P2M_Formalism_L2_SG_Pf_NcVal_AriEta__o_apply_240e3ebb64e6
-- name    : P2M_Formalism_L2_SG_Pf_NcVal_AriEta__o_apply_240e3ebb64e6
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:19:24.472175+00:00
-- url     : https://prove2.me/theorems/b1f73695-3ffe-52b6-99fb-857850568642
-- title:
--   P2 M Formalism L2 SG Pf Nc Val Ari Eta  o apply 240e3ebb64e6: P2 M Formalism L2 SG Pf Nc Val Ari Eta  o apply 240e3ebb64e6
-- statement:
--   The P2 M Formalism L2 SG Pf Nc Val Ari Eta  o apply 240e3ebb64e6 construction uses the P2 M Formalism L2 SG Pf Nc Val Ari Eta  o apply 240e3ebb64e6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/AriEta.lean#L30-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/AriEta.lean#L30-L30

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_23.hex_f1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Adelic
import Definitions.hex_85.hex_49.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_AriEta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial IsDedekindDomain NumberField IsLocalRing
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcVal Formalism.L2.SG.Pf.NcVal.AriEta
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.LocVol
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

theorem P2M_Formalism_L2_SG_Pf_NcVal_AriEta__o_apply_240e3ebb64e6 (x : 𝓞 F) : ψo v x = ((x : F) : v.adicCompletion F) := by sorry

alias «Formalism».«L2».«SG».«Pf».«NcVal».«AriEta».«ψo_apply» := P2M_Formalism_L2_SG_Pf_NcVal_AriEta__o_apply_240e3ebb64e6
