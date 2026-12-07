-- Prove2me | Theorems.hex_80.hex_f3.Thm_GlobalTheory_ThetaSiegelRat_exists_ratCoord
-- name    : GlobalTheory.ThetaSiegelRat.exists_ratCoord
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:16:53.679484+00:00
-- url     : https://prove2.me/theorems/80f3b47c-ef2f-538f-b5dc-3fc33fd7bfb4
-- title:
--   Theta Siegel Rat: exists rat Coord
-- statement:
--   The Theta Siegel Rat construction uses the exists rat Coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaSumDoubledWeilFixedDiagonalStabilizer.lean#L121-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaSumDoubledWeilFixedDiagonalStabilizer.lean#L121-L159

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantForm
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_d4.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSumDiagonalIntegralRationalHeisenbergStatement
import Definitions.hex_e1.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicModuleNormRationalUnitEqOneStatement
import Definitions.hex_70.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSumDoubledWeilFixedDiagonalStabilizer
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ThetaSiegelRat

theorem GlobalTheory.ThetaSiegelRat.exists_ratCoord {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (hE : Module.finrank F E = 2) {a b : ℕ} {κ : Type} [Fintype κ] (hκ : Fintype.card κ = a * b)
    {B : Matrix (Fin a) (Fin b) (AE F E) → Matrix (Fin a) (Fin b) (AE F E) → AF F} (d : Darboux B κ)
    (hrat : ∀ x : Matrix (Fin a) (Fin b) E, ∃ y z : κ → F,
      d.e (incM F x) = (fun i => algebraMap F (AF F) (y i), fun i => algebraMap F (AF F) (z i))) :
    ∃ r : Matrix (Fin a) (Fin b) E ≃ (κ → F) × (κ → F), ∀ x,
      d.e (incM F x) = (fun i => algebraMap F (AF F) ((r x).1 i), fun i => algebraMap F (AF F) ((r x).2 i)) := by sorry
