-- Prove2me | Theorems.hex_7a.hex_c0.Thm_GlobalTheory_AlgWtF_DDHwT_wOf_eig
-- name    : GlobalTheory.AlgWtF.DDHwT.wOf_eig
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:21:23.060391+00:00
-- url     : https://prove2.me/theorems/7ac0329a-493b-5d37-b082-439c1558e47f
-- title:
--   DDHw T: w Of eig
-- statement:
--   The DDHw T construction uses the w Of eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HighestWeightDoubleDualUpperTriangularEigenvecto.lean#L77-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HighestWeightDoubleDualUpperTriangularEigenvecto.lean#L77-L99

import Mathlib
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Definitions.hex_13.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightTensorDualRepDualHighestWeightAtEmbedding
import Definitions.hex_bf.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ZariskiDenseRationalPointsDefiniteUnitaryCharZerStatement
import Definitions.hex_85.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryRationalPointMatrixHomSurjectiveOnto
import Definitions.hex_5b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HighestWeightDoubleDualUpperTriangularEigenvecto
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.AlgWtF GlobalTheory.AlgWtF.DDHwT
open Formalism.L2.DIV
variable {ι : Type} [Fintype ι] {n : ℕ} {K : Type} [Field K]

theorem GlobalTheory.AlgWtF.DDHwT.wOf_eig (lam : ι → DomWeight n) (M : ι → Matrix (Fin n) (Fin n) K)
    (hMV : ∀ F ∈ VV K lam, Formalism.GradedWeylDivisibility.blockAct K M F ∈ VV K lam) (c χ : K) (hc : c ≠ 0) (u : VVIdx lam → K)
    (h : ∀ i, ∑ j, c * DDHw.coord lam i (Formalism.GradedWeylDivisibility.blockAct K M (bVVfun K lam j)) * u j = χ * u i) :
    Formalism.GradedWeylDivisibility.blockAct K M (wOf lam u) = (c⁻¹ * χ) • wOf lam u := by sorry
