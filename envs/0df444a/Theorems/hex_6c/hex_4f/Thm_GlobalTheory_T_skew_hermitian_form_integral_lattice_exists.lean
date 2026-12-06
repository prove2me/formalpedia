-- Prove2me | Theorems.hex_6c.hex_4f.Thm_GlobalTheory_T_skew_hermitian_form_integral_lattice_exists
-- name    : GlobalTheory.T.skew_hermitian_form_integral_lattice_exists
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:04:38.999299+00:00
-- url     : https://prove2.me/theorems/6c4f00bf-71f1-51e4-937a-c32dcf5d9b81
-- title:
--   T: skew hermitian form integral lattice exists
-- statement:
--   The T construction uses the skew hermitian form integral lattice exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewHermitianFormIntegralLatticeExistsStatement.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewHermitianFormIntegralLatticeExistsStatement.lean#L15-L16

import Mathlib
import Definitions.hex_0b.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianFormIntegralLatticeExists
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_5d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFundamentalDomainMulRight
import Definitions.hex_25.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_AdelicIsomorphismStatement
import Definitions.hex_45.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_UnitaryPointsRankZeroSubsingleton
import Definitions.hex_e6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BridgeSIsBridge
import Definitions.hex_82.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianFormIntegralLatticeExistsStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThetaCplV
open Matrix
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.skew_hermitian_form_integral_lattice_exists : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (d r s : ℕ) (W : Spc F E d), B.IsGood σ → W.IsSkew σ B r s → Even d → ∀ c : E, c ≠ 0 → σ c = -c → Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.IsHermND σ (c • W.J.map σ) ∧ ∃ L : Submodule (𝓞 E) (Fin d → E), L.FG ∧ Submodule.span E (L : Set (Fin d → E)) = ⊤ ∧ ∀ x : Fin d → E, x ∈ L ↔ ∀ y ∈ L, Formalism.UG.hform (σ : E →+* E) (c • W.J.map σ) y x ∈ (algebraMap (𝓞 E) E).range := by sorry
