-- Prove2me | Theorems.hex_77.hex_e0.Thm_P2M_Formalism_L2_SG_Pf_NcS_IntWittPf_oev_smul__72c675a1c468
-- name    : P2M_Formalism_L2_SG_Pf_NcS_IntWittPf_oev_smul__72c675a1c468
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T16:17:45.108978+00:00
-- url     : https://prove2.me/theorems/77e047f2-6d14-51c7-8854-b8f933bc93b4
-- title:
--   P2 M Formalism L2 SG Pf Nc S Int Witt Pf oev smul  72c675a1c468: P2 M Formalism L2 SG Pf Nc S Int Witt Pf oev smul  72c675a1c468
-- statement:
--   The P2 M Formalism L2 SG Pf Nc S Int Witt Pf oev smul  72c675a1c468 construction uses the P2 M Formalism L2 SG Pf Nc S Int Witt Pf oev smul  72c675a1c468 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcSIntWittOEv.lean#L129-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcSIntWittOEv.lean#L129-L131

import Mathlib
import Definitions.hex_b7.hex_70.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSKfOrb
import Definitions.hex_f4.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSIntWittOEv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcS Formalism.L2.SG.Pf.NcS.IntWittPf
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol NumberField IsDedekindDomain Filter
  Matrix Formalism.L2.SG.Pf.NcS.KfOrbPf
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))

theorem P2M_Formalism_L2_SG_Pf_NcS_IntWittPf_oev_smul__72c675a1c468 {r : Fv F v} (hr : r ∈ v.adicCompletionIntegers F) {z : Fv F v ⊗[F] E}
    (hz : z ∈ OEv (E := E) v) : r • z ∈ OEv (E := E) v := by sorry

alias «Formalism».«L2».«SG».«Pf».«NcS».«IntWittPf».«oev_smul'» := P2M_Formalism_L2_SG_Pf_NcS_IntWittPf_oev_smul__72c675a1c468
