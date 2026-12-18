-- Prove2me | Theorems.hex_61.hex_c7.Thm_GlobalTheory_EigWhole_comp_eq
-- name    : GlobalTheory.EigWhole.comp_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T06:46:46.997659+00:00
-- url     : https://prove2.me/theorems/61c78077-a0eb-583b-a282-9943c10df7d7
-- title:
--   Eig Whole: comp eq
-- statement:
--   The Eig Whole construction uses the comp eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHomogeneousSides.lean#L130-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHomogeneousSides.lean#L130-L164

import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Definitions.hex_65.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArTopTrue
import Definitions.hex_d5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ScaleZeroComp
import Definitions.hex_1e.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialNumeratorLinearExtension
import Definitions.hex_b0.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveClIsHomogeneous
import Definitions.hex_0e.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayAgree
import Definitions.hex_13.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualMapCompEpsMul
import Definitions.hex_79.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousSides
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_98.hex_98.Thm_GlobalTheory_LocTriv_comp_eq
import Theorems.hex_29.hex_cb.Thm_GlobalTheory_Reg_ChartCompat_comp_eq
import Theorems.hex_27.hex_09.Thm_GlobalTheory_SS_Extends_comp_eq
import Theorems.hex_d8.hex_71.Thm_GlobalTheory_ZV_ActsBy_comp_eq
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_fe.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_TB_JGPf_comp_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField MvPolynomial CategoryTheory AlgebraicGeometry
open Formalism.BasicNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open GlobalTheory GlobalTheory.EigWhole
open GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Mean4 GlobalTheory.Published GlobalTheory.FlagAr
variable {D : D7} (O : Setup D)

theorem GlobalTheory.EigWhole.comp_eq (hM : RamModel) (hC : ArCalc) (hD : ArDegree) (hO : O.Core) (B : ℝ) (hB : 2 ≤ B) (R : ℝ)
    (hR : 2 ≤ R) (c : O.s.Comp) (hA : AwayAgree O (Pad.setB O.κ B) R c) :
    numL ((arIn O.s O.Φ O.met.hm).num c) (dimFl D.what₂.Tau O.N + 1)
        (rename (fun y => (arIn O.s O.Φ O.met.hm).root (ArIn.ind (Pad.setB O.κ B)) R y c) (testF O.Y)) =
      numL ((arIn O.s O.Φ O.met.hm).num c) (dimFl D.what₂.Tau O.N + 1)
        ((arIn O.s O.Φ O.met.hm).mixEv (Pad.setB O.κ B) R 1 c
          (X (Sum.inr (false, 2)) * DV.tagDR D.what₂.Tau O.N (curveCl D.what₂.Tau O.N O.j))) := by sorry
