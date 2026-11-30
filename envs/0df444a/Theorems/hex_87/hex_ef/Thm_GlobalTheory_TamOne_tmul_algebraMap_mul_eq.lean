-- Prove2me | Theorems.hex_87.hex_ef.Thm_GlobalTheory_TamOne_tmul_algebraMap_mul_eq
-- name    : GlobalTheory.TamOne.tmul_algebraMap_mul_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:00:40.177844+00:00
-- url     : https://prove2.me/theorems/87ef114f-ed75-51af-9c89-a0f7ae4b34ce
-- title:
--   Tam One: tmul algebra Map mul eq
-- statement:
--   The Tam One construction uses the tmul algebra Map mul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalIntegersQuotientSurjection.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalIntegersQuotientSurjection.lean#L19-L21

import Mathlib
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_d2.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIntegersQuotientSurjection
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
open scoped WithZero
open GlobalTheory GlobalTheory.TamOne
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.TamOne.tmul_algebraMap_mul_eq {F E' A : Type} [Field F] [Field E'] [Algebra F E'] [CommRing A] [Algebra F A]
    (c : F) (a : A) (y : E') : a ⊗ₜ[F] (algebraMap F E' c * y) = (algebraMap F A c * a) ⊗ₜ[F] y := by sorry
