-- Prove2me | Theorems.hex_69.hex_d7.Thm_GlobalTheory_TamOne_exists_sub_intLocIncl_mem_map
-- name    : GlobalTheory.TamOne.exists_sub_intLocIncl_mem_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:00:34.467054+00:00
-- url     : https://prove2.me/theorems/69d7b96e-d446-54d6-9ea3-c5947c600655
-- title:
--   Tam One: exists sub int Loc Incl mem map
-- statement:
--   The Tam One construction uses the exists sub int Loc Incl mem map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalIntegersQuotientSurjection.lean#L109-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalIntegersQuotientSurjection.lean#L109-L171

import Mathlib
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_d2.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIntegersQuotientSurjection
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

theorem GlobalTheory.TamOne.exists_sub_intLocIncl_mem_map (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)))
    (z : intLoc (maximalRealSubfield E) E v) :
    ∃ x : 𝓞 E, z - intLocIncl v x ∈ (extIdeal v).map (intLocIncl v) := by sorry
