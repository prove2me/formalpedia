-- Prove2me | Theorems.hex_a6.hex_14.Thm_Formalism_L2_SG_Pf_PCount_tupZ_eq_x0L_at
-- name    : Formalism.L2.SG.Pf.PCount.tupZ_eq_x0L_at
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T04:21:12.589623+00:00
-- url     : https://prove2.me/theorems/a614cf79-150d-5f40-9d20-11a3fcef84b1
-- title:
--   PCount: tup Z eq x0 L at
-- statement:
--   The PCount construction uses the tup Z eq x0 L at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/PartnerCount.lean#L218-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/PartnerCount.lean#L218-L276

import Definitions.hex_45.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumBTup
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
import Definitions.hex_eb.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PairValPf
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Definitions.hex_6d.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumACut
import Definitions.hex_22.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AtPtRel
import Definitions.hex_3c.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCount
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.PCount
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB
open Classical ValuativeRel
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.TermLoc Formalism.MainNotions.S.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
  {δ : ∀ p : PlF D, (D.s.atP p).Fp}

theorem Formalism.L2.SG.Pf.PCount.tupZ_eq_x0L_at (hA : ∀ p, Agree δ M p) (u u' : D.what₂.Word) {w : Point D.host.E (D.R.rS + 1)}
    {Z L U : PairVal.MatR D} (hL : IsLo L) (hU : IsUp U) (hZ : Z * Sg D.host.E D.R.rS = L * ptMat w * U)
    (p : PlF D) (hM : (M p).split = none) (hd1 : δ p ∈ 𝒪[(D.s.atP p).Fp]) (hd2 : (δ p)⁻¹ ∈ 𝒪[(D.s.atP p).Fp])
    (hu1 : (D.s.atP p).ιE ((uP p : ℚ) : D.host.E) ∈ (D.s.atP p).O)
    (hu2 : (D.s.atP p).ιE (((uP p : ℚ) : D.host.E))⁻¹ ∈ (D.s.atP p).O)
    (hent : ∀ a b, (D.s.atP p).ιE (L a b) ∈ (D.s.atP p).O ∧ (D.s.atP p).ιE (U a b) ∈ (D.s.atP p).O ∧
      (D.s.atP p).ιE (L⁻¹ a b) ∈ (D.s.atP p).O ∧ (D.s.atP p).ιE (U⁻¹ a b) ∈ (D.s.atP p).O) :
    tupZ M δ u u' Z p = x0L M δ (D.mem u).A.T (D.mem u').A.T p w := by sorry
