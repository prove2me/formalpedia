-- Prove2me | Theorems.hex_9a.hex_c9.Thm_P2M_Formalism_L2_SG_Pf_Cnt_alpha_split__e8c013b11e82
-- name    : P2M_Formalism_L2_SG_Pf_Cnt_alpha_split__e8c013b11e82
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:01:58.423064+00:00
-- url     : https://prove2.me/theorems/9ac95786-512a-55fa-8d8b-314fa39512b6
-- title:
--   P2 M Formalism L2 SG Pf Cnt alpha split  e8c013b11e82: P2 M Formalism L2 SG Pf Cnt alpha split  e8c013b11e82
-- statement:
--   The P2 M Formalism L2 SG Pf Cnt alpha split  e8c013b11e82 construction uses the P2 M Formalism L2 SG Pf Cnt alpha split  e8c013b11e82 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/DensProdValOf.lean#L20-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/DensProdValOf.lean#L20-L33

import Mathlib
import Definitions.hex_a6.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DensCut
import Definitions.hex_27.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_ResidueFieldCard
import Definitions.hex_3f.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DensProdValOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt
open Formalism.HermitianLattices.Ext.L3
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem P2M_Formalism_L2_SG_Pf_Cnt_alpha_split__e8c013b11e82 {K F : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F] [Algebra F K]
    (𝔭 : Ideal (𝓞 F)) {a b : ℕ} (hab : a ≤ b) :
    alphaStd K 𝔭 b = alphaStd K 𝔭 a *
      ∏ i ∈ Finset.Icc (a + 1) b, (1 - etaF K F 𝔭 ^ i * (Ideal.absNorm 𝔭 : ℝ) ^ (-(i : ℤ))) := by sorry

alias «Formalism».«L2».«SG».«Pf».«Cnt».«alpha_split'» := P2M_Formalism_L2_SG_Pf_Cnt_alpha_split__e8c013b11e82
