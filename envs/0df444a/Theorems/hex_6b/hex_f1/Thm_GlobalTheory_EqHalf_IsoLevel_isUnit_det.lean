-- Prove2me | Theorems.hex_6b.hex_f1.Thm_GlobalTheory_EqHalf_IsoLevel_isUnit_det
-- name    : GlobalTheory.EqHalf.IsoLevel.isUnit_det
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T01:45:48.601196+00:00
-- url     : https://prove2.me/theorems/6bf1f317-9c16-5eb7-9cdf-2bf7a8c86812
-- title:
--   Iso Level: is Unit det
-- statement:
--   The Iso Level construction uses the is Unit det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalHeightPrimeVanishing.lean#L37-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalHeightPrimeVanishing.lean#L37-L59

import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_0e.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayAgree
import Definitions.hex_38.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NatCastNeZeroG
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_df.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatMatTransposeMulGram
import Definitions.hex_73.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LengthLetters
import Definitions.hex_dd.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyResultOfHodgeTateKernel
import Definitions.hex_e5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralityResult
import Definitions.hex_40.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateKernelAtPoint
import Definitions.hex_b8.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteNormEqDrViaPower
import Definitions.hex_51.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentVectorsUniversalBasis
import Definitions.hex_8d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TangentSectionsOnNormalModel
import Definitions.hex_a2.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LieEigenspaceFrameCoordinatesComp
import Definitions.hex_b6.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniqueIntegralLiftNormPInverse
import Definitions.hex_e5.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalHeightPrimeVanishing
import Theorems.hex_4c.hex_d1.Thm_GlobalTheory_IsSiegel_isUnit_det
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_2f.hex_70.Thm_GlobalTheory_SplitGenus_isUnit_det
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_UnipotentInvariant_BiInvariant_transpose
import Theorems.hex_aa.hex_0c.Thm_ReciprocityTheory_PGsh_Lat_isUnit_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx GlobalTheory.ConstLat
open scoped Classical
open GlobalTheory.EqHalf
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EqHalf GlobalTheory.EqHalf.IsoLevel
open scoped TensorProduct Matrix
variable {p : ℕ} [Fact p.Prime] {T : Type} [AddCommGroup T] [Module ℤ_[p] T] {N : ℕ}

theorem GlobalTheory.EqHalf.IsoLevel.isUnit_det {G : Matrix (Fin N) (Fin N) ℤ_[p]} {u : ℤ_[p]ˣ} {B J : Matrix (Fin N) (Fin N) ℤ}
    (hBJ : B.transpose * J = 1) (h : ∀ m m', (p : ℤ_[p]) ∣ G m m' - u * (B m m' : ℤ_[p])) : IsUnit G.det := by sorry
