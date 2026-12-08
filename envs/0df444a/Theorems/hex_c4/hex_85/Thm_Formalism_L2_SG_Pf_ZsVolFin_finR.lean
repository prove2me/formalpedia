-- Prove2me | Theorems.hex_c4.hex_85.Thm_Formalism_L2_SG_Pf_ZsVolFin_finR
-- name    : Formalism.L2.SG.Pf.ZsVolFin.finR
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T04:08:51.304062+00:00
-- url     : https://prove2.me/theorems/c485b899-ff18-52e0-8be5-ddcfbb067fc1
-- title:
--   Zs Vol Fin: fin R
-- statement:
--   The Zs Vol Fin construction uses the fin R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ZsVolFin.lean#L72-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ZsVolFin.lean#L72-L88

import Definitions.hex_4d.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ZsVolOrb
import Definitions.hex_af.hex_58.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CntIso
import Definitions.hex_53.hex_d4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_OFRepAll
import Definitions.hex_37.hex_04.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_OrbitCountSecondStage
import Definitions.hex_36.hex_1e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_OrbitFiniteOf
import Definitions.hex_8b.hex_4e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ZsVolFin
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ZsVolFin
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal PI.UnitaryGroupMassFormula.CntFormula
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.SG.Pf.ZsVolFin.finR (D : Formalism.BasicNotions.D7) (u u' : D.what₂.Word) (F0 : FlagG (VS D) D.R.rS (Tn u))
    (what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)) (hR : IsRowReps D F0 what₂) (Z : MatZ D)
    (Λ : Submodule (𝓞 D.host.E) (VS D).V) (hΛ : Λ ∈ what₂) : cntE (Tn u') F0 Λ Z ≠ ⊤ := by sorry
