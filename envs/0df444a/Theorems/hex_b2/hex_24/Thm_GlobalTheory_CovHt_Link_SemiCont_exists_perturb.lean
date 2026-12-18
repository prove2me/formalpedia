-- Prove2me | Theorems.hex_b2.hex_24.Thm_GlobalTheory_CovHt_Link_SemiCont_exists_perturb
-- name    : GlobalTheory.CovHt.Link.SemiCont.exists_perturb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-17T21:54:06.805183+00:00
-- url     : https://prove2.me/theorems/b224979e-ab6c-5d34-82f0-76a220f72f04
-- title:
--   Semi Cont: exists perturb
-- statement:
--   The Semi Cont construction uses the exists perturb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicPointAffineApprox.lean#L21-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicPointAffineApprox.lean#L21-L67

import Mathlib
import Definitions.hex_51.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DrAtNonneg
import Definitions.hex_45.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GrNormPosOfBasis
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_23.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineEigenframeFlag
import Definitions.hex_20.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TangentBasisOfSplitTorsion
import Definitions.hex_da.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineStableTangentBasis
import Definitions.hex_9d.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreModelChartValues
import Definitions.hex_3f.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicPointAffineApprox
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec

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
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Pad.Guard GlobalTheory.TrueGeo GlobalTheory.Cartier
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.FlagEmb (StabBasis Tn)
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.CovHt.Link.SemiCont

theorem GlobalTheory.CovHt.Link.SemiCont.exists_perturb {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C] {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) C) (hA : Function.Injective A.mulVec) :
    ∃ η : ℝ, 0 < η ∧ ∀ A' : Matrix (Fin n) (Fin m) C, (∀ j i, ‖A' j i - A j i‖ < η) →
      ∀ cf, (∀ j, ‖A'.mulVec cf j‖ ≤ 1) ↔ ∀ j, ‖A.mulVec cf j‖ ≤ 1 := by sorry
