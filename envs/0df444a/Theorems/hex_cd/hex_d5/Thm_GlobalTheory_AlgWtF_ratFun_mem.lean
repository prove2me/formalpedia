-- Prove2me | Theorems.hex_cd.hex_d5.Thm_GlobalTheory_AlgWtF_ratFun_mem
-- name    : GlobalTheory.AlgWtF.ratFun_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:49:06.628921+00:00
-- url     : https://prove2.me/theorems/cdd58550-aeca-5896-b1f1-c061e62993f1
-- title:
--   Alg Wt F: rat Fun mem
-- statement:
--   The Alg Wt F construction uses the rat Fun mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IncludeLInjective.lean#L36-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IncludeLInjective.lean#L36-L36

import Mathlib
import Definitions.hex_92.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentAndTwistData
import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_d6.hex_45.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_FiniteAdeleRingNontrivial
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.Aut Formalism.BasicNotions
open GlobalTheory GlobalTheory.AlgWtF
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}

theorem GlobalTheory.AlgWtF.ratFun_mem (γ : GQ L n) : ratFun γ ∈ GQ0 L n := by sorry
