-- Prove2me | Theorems.hex_7d.hex_8a.Thm_GlobalTheory_SUVolLower_exists_lie_basis
-- name    : GlobalTheory.SUVolLower.exists_lie_basis
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T18:16:04.167842+00:00
-- url     : https://prove2.me/theorems/7d8a5698-3521-5a56-995f-465950711e03
-- title:
--   SUVol Lower: exists lie basis
-- statement:
--   The SUVol Lower construction uses the exists lie basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecialUnitaryVolumeFamily.lean#L60-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecialUnitaryVolumeFamily.lean#L60-L74

import Mathlib
import Definitions.hex_5d.hex_81.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OneMeasureSizes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_5f.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryLieBasis
import Definitions.hex_97.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralMultipleInLieLattice
import Definitions.hex_9a.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormCmTypeProductSq
import Definitions.hex_96.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormTraceFormDetIndexStatement
import Definitions.hex_70.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieLatticeDualIndex
import Definitions.hex_2c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFactorProductBound
import Definitions.hex_10.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramDiagonalSignatureTracelessBasisStatement
import Definitions.hex_74.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodLocalVolumeFactorLeZetaStatement
import Definitions.hex_cc.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryVolumeFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.FWT GlobalTheory.CovTop
noncomputable section
open GlobalTheory GlobalTheory.SUVolLower
open IsDedekindDomain MeasureTheory Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol
open scoped ENNReal

theorem GlobalTheory.SUVolLower.exists_lie_basis {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
    (G : Matrix (Fin r) (Fin r) E) (Λ : Submodule (𝓞 E) (Fin r → E)) (hΛ : SelfDualLat G Λ) :
    ∃ e : Fin (r ^ 2 - 1) → Matrix (Fin r) (Fin r) E,
      (∀ i, e i ∈ lieLat G Λ) ∧ LinearIndependent (maximalRealSubfield E) e := by sorry
