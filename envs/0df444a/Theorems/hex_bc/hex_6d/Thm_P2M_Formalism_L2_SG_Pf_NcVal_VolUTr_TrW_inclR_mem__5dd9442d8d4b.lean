-- Prove2me | Theorems.hex_bc.hex_6d.Thm_P2M_Formalism_L2_SG_Pf_NcVal_VolUTr_TrW_inclR_mem__5dd9442d8d4b
-- name    : P2M_Formalism_L2_SG_Pf_NcVal_VolUTr_TrW_inclR_mem__5dd9442d8d4b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T13:03:32.476069+00:00
-- url     : https://prove2.me/theorems/bc6de1d8-b708-592e-a722-e73ab7725aa6
-- title:
--   P2 M Formalism L2 SG Pf Nc Val Vol UTr Tr W incl R mem  5dd9442d8d4b: P2 M Formalism L2 SG Pf Nc Val Vol UTr Tr W incl R mem  5dd9442d8d4b
-- statement:
--   The P2 M Formalism L2 SG Pf Nc Val Vol UTr Tr W incl R mem  5dd9442d8d4b construction uses the P2 M Formalism L2 SG Pf Nc Val Vol UTr Tr W incl R mem  5dd9442d8d4b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/VolUTr.lean#L63-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/VolUTr.lean#L63-L64

import Mathlib
import Definitions.hex_d5.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianType_ContinuousTrESymm
import Definitions.hex_48.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DiffProd
import Definitions.hex_e9.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolUTr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcVal Formalism.L2.SG.Pf.NcVal.VolUTr
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocVol Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.NcVal.VolUTr.TrW
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (v : HeightOneSpectrum (𝓞 F))

theorem P2M_Formalism_L2_SG_Pf_NcVal_VolUTr_TrW_inclR_mem__5dd9442d8d4b (a : 𝓞 E) : inclR (F := F) (Fv F v) (a : E) ∈ OEv (E := E) v := by sorry

alias «Formalism».«L2».«SG».«Pf».«NcVal».«VolUTr».«TrW».«inclR_mem'» := P2M_Formalism_L2_SG_Pf_NcVal_VolUTr_TrW_inclR_mem__5dd9442d8d4b
