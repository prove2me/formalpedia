-- Prove2me | Theorems.hex_69.hex_e7.Thm_Formalism_L2_SG_Pf_NcS_LocSBPf_kv_compact_open
-- name    : Formalism.L2.SG.Pf.NcS.LocSBPf.kv_compact_open
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:42:40.355882+00:00
-- url     : https://prove2.me/theorems/69e70448-9565-5e9c-9393-1b3d64c040bc
-- title:
--   Loc SBPf: kv compact open
-- statement:
--   The Loc SBPf construction uses the kv compact open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcSLocSB.lean#L117-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcSLocSB.lean#L117-L189

import Mathlib
import Definitions.hex_b7.hex_70.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSKfOrb
import Definitions.hex_3d.hex_18.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DetAdmA
import Definitions.hex_f7.hex_b3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DetAdmC
import Definitions.hex_ed.hex_38.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensFibV
import Definitions.hex_c8.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TopoGram
import Definitions.hex_66.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LatStab
import Definitions.hex_10.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensPos
import Definitions.hex_ae.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSLocSB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcS Formalism.L2.SG.Pf.NcS.LocSBPf
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol NumberField IsDedekindDomain
  MeasureTheory Topology Filter
open Formalism.L2.SG.Pf.NcS.FinVolSk Formalism.L2.SG.Pf.NcS.KfOrbPf
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
variable [FiniteDimensional F E]

theorem Formalism.L2.SG.Pf.NcS.LocSBPf.kv_compact_open (L : Submodule (𝓞 E) (Fin n → E)) (hL : Submodule.IsLattice E L)
    (v : HeightOneSpectrum (𝓞 F)) :
    IsCompact (Formalism.L2.SG.TypedSets.Kv σ J (L : Set (Fin n → E)) v) ∧
      IsOpen (Formalism.L2.SG.TypedSets.Kv σ J (L : Set (Fin n → E)) v) := by sorry
