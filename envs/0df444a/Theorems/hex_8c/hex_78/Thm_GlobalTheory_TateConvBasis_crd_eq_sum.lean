-- Prove2me | Theorems.hex_8c.hex_78.Thm_GlobalTheory_TateConvBasis_crd_eq_sum
-- name    : GlobalTheory.TateConvBasis.crd_eq_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:12:58.949485+00:00
-- url     : https://prove2.me/theorems/8c78643a-9fba-5ffc-881e-388acf1033b7
-- title:
--   Tate Conv Basis: crd eq sum
-- statement:
--   The Tate Conv Basis construction uses the crd eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactSupportSchwartzDecay.lean#L31-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactSupportSchwartzDecay.lean#L31-L45

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingConfigurationLeviIntegralImports
import Definitions.hex_e9.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralBoundLtTop
import Definitions.hex_e9.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactSupportSchwartzDecay
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.TateConvBasis

theorem GlobalTheory.TateConvBasis.crd_eq_sum {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {m : ℕ}
    (b₀ : Module.Basis (Fin m) F E) (x : AE F E) (j : Fin (Module.finrank F E)) :
    GlobalTheory.XTermMaj.crd F E x j = ∑ i, algebraMap F (AF F) ((Module.finBasis F E).repr (b₀ i) j) *
      (Algebra.TensorProduct.basis (AF F) b₀).equivFun x i := by sorry
