-- Prove2me | Theorems.hex_7c.hex_c8.Thm_P2M_GlobalTheory_StabNormal_fix_of_mem_closure__16f4c9a49649
-- name    : P2M_GlobalTheory_StabNormal_fix_of_mem_closure__16f4c9a49649
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:18:16.995717+00:00
-- url     : https://prove2.me/theorems/7cc83e6c-02c3-596a-8f14-632d35f27c65
-- title:
--   P2 M Global Theory Stab Normal fix of mem closure  16f4c9a49649: P2 M Global Theory Stab Normal fix of mem closure  16f4c9a49649
-- statement:
--   The P2 M Global Theory Stab Normal fix of mem closure  16f4c9a49649 construction uses the P2 M Global Theory Stab Normal fix of mem closure  16f4c9a49649 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentNormalizerRational.lean#L34-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentNormalizerRational.lean#L34-L40

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_07.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFundamentalDomainClosure
import Definitions.hex_33.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentNormalizerRational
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
noncomputable section
open GlobalTheory GlobalTheory.StabNormal
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_GlobalTheory_StabNormal_fix_of_mem_closure__16f4c9a49649 {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (x : Fin n → AE F E) {q : UA σ J}
    (hq : q ∈ Subgroup.closure {g : UA σ J | mat g *ᵥ x = x}) : mat q *ᵥ x = x := by sorry

alias «GlobalTheory».«StabNormal».«fix_of_mem_closure'» := P2M_GlobalTheory_StabNormal_fix_of_mem_closure__16f4c9a49649
