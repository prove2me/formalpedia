-- Prove2me | Theorems.hex_66.hex_80.Thm_GlobalTheory_TypeOrthogonality_rt_of_mem_fixN
-- name    : GlobalTheory.TypeOrthogonality.rt_of_mem_fixN
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:11:36.854494+00:00
-- url     : https://prove2.me/theorems/66800671-fd15-5cd1-b99c-a69f5e76eda3
-- title:
--   Type Orthogonality: rt of mem fix N
-- statement:
--   The Type Orthogonality construction uses the rt of mem fix N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TypeOrthOfAvTied.lean#L114-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TypeOrthOfAvTied.lean#L114-L116

import Mathlib
import Definitions.hex_44.hex_87.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BlockSplitAll
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_5b.hex_86.Def_Formalism_LocalToGlobal_GaloisLevelStructure_Checks
import Definitions.hex_d4.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypeOrthOfAvTied
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.TypeOrthogonality
open ComplexConjugate NumberField Formalism.L2 ReciprocityTheory.Aut Formalism.AUTREP
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
  {W : Type} [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.TypeOrthogonality.rt_of_mem_fixN {N : ℕ} {f : GAf L n → W} (hf : f ∈ fixN L n W N) {κ : GAf L n}
    (hκ : NG.Cong L n N κ) : NG.rt L n κ f = f := by sorry
