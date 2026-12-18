-- Prove2me | Theorems.hex_56.hex_7a.Thm_GlobalTheory_CloseReg_local_close
-- name    : GlobalTheory.CloseReg.local_close
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:02:36.253307+00:00
-- url     : https://prove2.me/theorems/567a133d-fac2-520f-bfa9-f4fa720f76f0
-- title:
--   Close Reg: local close
-- statement:
--   The Close Reg construction uses the local close property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosenessStatement.lean#L69-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosenessStatement.lean#L69-L164

import Mathlib
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_d5.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogPowerSqrtLeCubeRootStatement
import Definitions.hex_2b.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KaehlerBallIntegralBoundStatement
import Definitions.hex_0a.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartCompactCoverBoundsStatement
import Definitions.hex_df.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosenessStatement
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.HeightParts
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory MeasureTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.L2DbarEstimates
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ChernReg GlobalTheory.CxPts GlobalTheory.TrueGeo
open GlobalTheory GlobalTheory.CloseReg

theorem GlobalTheory.CloseReg.local_close (hK : KernelSt) {D : D7} (O : Setup D) (x : ToroidalCompactificationData O.s) (P : PolOf x O.Φ) (h : O.CoreWith x P)
    (Cg μ : ℝ) (hCg : 0 ≤ Cg) (hμ : 0 ≤ μ)
    (hgr : ∀ c σ τ i (ch : AlgChart (O.var c).str σ (O.var c).dim), ∀ y ∈ ch.e.source, y ∈ offBd O.Φ c σ →
      DifferentiableAt ℝ (psi O x c σ τ i ∘ ch.e.symm) (ch.e y) ∧ ∀ ξ : V (O.var c).dim,
        |fderiv ℝ (psi O x c σ τ i ∘ ch.e.symm) (ch.e y) ξ| ≤
          Cg * O.met.r c σ y ^ μ * Real.exp (O.met.r c σ y / 2) * √(P.om c σ ch y ξ.ofLp))
    (c : O.s.Comp) (σ : D.what₂.LL →+* ℂ) :
    ∃ A B t₁ : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 < t₁ ∧ ∀ t : ℝ, 0 < t → t ≤ t₁ → ∀ τ (i : Fin O.N), ∀ y ∈ offBd O.Φ c σ,
      O.met.r c σ y ≤ Real.log (1 / t) →
      rho (P.om c σ) (P.exph c σ) (psi O x c σ τ i) y t - psi O x c σ τ i y ≤
        A * (Real.log (1 / t) + B) ^ μ * t ^ ((1 : ℝ) / 2) := by sorry
