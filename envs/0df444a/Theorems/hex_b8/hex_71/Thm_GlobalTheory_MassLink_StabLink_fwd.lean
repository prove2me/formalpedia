-- Prove2me | Theorems.hex_b8.hex_71.Thm_GlobalTheory_MassLink_StabLink_fwd
-- name    : GlobalTheory.MassLink.StabLink.fwd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T05:13:38.341395+00:00
-- url     : https://prove2.me/theorems/b87182e9-2a71-5f95-88e8-d60aefb6631f
-- title:
--   Stab Link: fwd
-- statement:
--   The Stab Link construction uses the fwd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecialUnitaryRationalMatrixCompatible.lean#L136-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecialUnitaryRationalMatrixCompatible.lean#L136-L165

import Mathlib
import Definitions.hex_8a.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsRestFurther
import Definitions.hex_37.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinCongMemLevEnv
import Definitions.hex_63.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SurjectiveReductionOntoFiniteLevelGroup
import Definitions.hex_0f.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryLiftInThetaGroupStatement
import Definitions.hex_46.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryRationalMatrixCompatible
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.FWT GlobalTheory.CovTop
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.MassLink GlobalTheory.MassLink.StabLink
open IsDedekindDomain Matrix Formalism.L2.Theta Formalism.BasicNotions.TH

theorem GlobalTheory.MassLink.StabLink.fwd (D : D7) (Tu : Type) (Cl : LevCh D Tu) (t0 : Tu) (hCl : Cl.Is t0) (i : Fin D.R.m)
    (s : Matrix (Fin D.R.r) (Fin D.R.r) (GlobalTheory.AdLat.RA (maximalRealSubfield D.host.E) D.host.E))
    (hlift : ((finHom (Wc D i) (GlobalTheory.MassLink.lift D i s)).val :
        Matrix (Fin (Wc D i).rank) (Fin (Wc D i).rank) (GlobalTheoryTheory.GenusMassVolumes.Af D.host.F ⊗[D.host.F] D.host.E)) =
      s.submatrix (Fin.cast (rank_Wc i)) (Fin.cast (rank_Wc i)))
    (g : GA D (Wc D i)) (γ : GL (Fin (Wc D i).rank) D.host.E) (γr : GL (Fin D.R.r) D.host.E)
    (hm : matHom (Wc D i) g = Formalism.UG.bc (GlobalTheoryTheory.GenusMassVolumes.inclR (GlobalTheoryTheory.GenusMassVolumes.AF D.host.F)) γ)
    (hγr : (γ : Matrix (Fin (Wc D i).rank) (Fin (Wc D i).rank) D.host.E).submatrix (Fin.cast (rank_Wc i).symm)
      (Fin.cast (rank_Wc i).symm) = (γr : Matrix (Fin D.R.r) (Fin D.R.r) D.host.E))
    (hk : Formalism.IndefR.Lev.finE (Wc D i) ((GlobalTheory.MassLink.lift D i s)⁻¹ * g * GlobalTheory.MassLink.lift D i s) ∈
      GlobalTheory.IndefiniteRowSideFullHecke.OneMeasureSizes.levW Cl i (LevelP.full Cl.Pg D.R.r ℂ)) :
    ∀ y ∈ GlobalTheory.AdLat.hat (maximalRealSubfield D.host.E) (GlobalTheory.MassLink.lat Cl i : Set (Fin D.R.r → D.host.E)),
      ∃ y' ∈ GlobalTheory.AdLat.hat (maximalRealSubfield D.host.E) (GlobalTheory.MassLink.lat Cl i : Set (Fin D.R.r → D.host.E)),
        GlobalTheory.UCls.ratM (maximalRealSubfield D.host.E) (γr : Matrix (Fin D.R.r) (Fin D.R.r) D.host.E) *ᵥ (s *ᵥ y) =
          s *ᵥ y' := by sorry
