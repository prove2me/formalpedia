-- Prove2me | Theorems.hex_c7.hex_7a.Thm_GlobalTheory_T_relIndex_local_congruence_eq_absNorm_pow
-- name    : GlobalTheory.T.relIndex_local_congruence_eq_absNorm_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:10:57.065143+00:00
-- url     : https://prove2.me/theorems/c77a4ef5-871c-5a1c-91ad-872499ecfd66
-- title:
--   T: rel Index local congruence eq abs Norm pow
-- statement:
--   The T construction uses the rel Index local congruence eq abs Norm pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexLocalCongruenceEqAbsNormPowStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexLocalCongruenceEqAbsNormPowStatement.lean#L11-L12

import Mathlib
import Definitions.hex_68.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexLocalCongruenceEqAbsNormPow
import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_a3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulVecMemGenLatSmul
import Definitions.hex_65.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexLocalCongruenceEqAbsNormPowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.relIndex_local_congruence_eq_absNorm_pow : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (G : Matrix (Fin r) (Fin r) E) (Λ : Submodule (𝓞 E) (Fin r → E)), 2 ≤ r → Unr E → SelfDualLat G Λ → ∀ (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) (k : ℕ), 1 ≤ k → (GlobalTheory.TamCnt.locCong (IsCMField.complexConj E).toAlgHom Gᵀ Λ v (k + 1)).relIndex (GlobalTheory.TamCnt.locCong (IsCMField.complexConj E).toAlgHom Gᵀ Λ v k) = Ideal.absNorm v.asIdeal ^ (r ^ 2 - 1) := by sorry
