-- Prove2me | Theorems.hex_82.hex_a8.Thm_GlobalTheory_LeviAtPlace_leviHom_map_piW
-- name    : GlobalTheory.LeviAtPlace.leviHom_map_piW
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:21:38.505168+00:00
-- url     : https://prove2.me/theorems/82a89c1f-1cfa-5389-b186-0fecabfe4e9e
-- title:
--   Levi At Place: levi Hom map pi W
-- statement:
--   The Levi At Place construction uses the levi Hom map pi W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalGLEmbeddingUnitary.lean#L250-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalGLEmbeddingUnitary.lean#L250-L255

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_41.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerOperatorHeisenbergLawApplyStatement
import Definitions.hex_e3.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationLocalityUnitaryGroupVStatement
import Definitions.hex_90.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilOperatorIsometrySchwartzBruhatStatement
import Definitions.hex_1d.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEqStatement
import Definitions.hex_a5.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerPreservesSchwartzBruhatStatement
import Definitions.hex_56.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodingerStatement
import Definitions.hex_d0.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartzStatement
import Definitions.hex_0e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinPartIdemMulMemIff
import Definitions.hex_0f.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalGLEmbeddingUnitary
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open scoped Matrix GlobalTheory.VacAny
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.LeviAtPlace
open GlobalTheory.EmbChart
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {v : HeightOneSpectrum (𝓞 F)} {n : ℕ}

theorem GlobalTheory.LeviAtPlace.leviHom_map_piW (h : IsCMExt F E σ) (t τ : E →ₐ[F] Fv F v) (J : Matrix (Fin n) (Fin n) E)
    (hJ : IsUnit (J.map t).det) (herm : ∀ i j, σ (J j i) = J i j) (g : GL (Fin n) (Fv F v)) :
    (mat (leviHom h t J hJ herm g)).map (piW τ) = (locMat h t J g).map (splitProj τ) := by sorry
