-- Prove2me | Theorems.hex_58.hex_c0.Thm_GlobalTheory_TamCnt_exists_int_mul_unif_pow
-- name    : GlobalTheory.TamCnt.exists_int_mul_unif_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:08:24.08403+00:00
-- url     : https://prove2.me/theorems/58c0ffc3-5188-5f40-9f5a-85ecdb8c831b
-- title:
--   Tam Cnt: exists int mul unif pow
-- statement:
--   The Tam Cnt construction uses the exists int mul unif pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeCompletionUniformizerPower.lean#L18-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeCompletionUniformizerPower.lean#L18-L49

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_a3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulVecMemGenLatSmul
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_5a.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCompletionUniformizerPower
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published GlobalTheory.SUCong
noncomputable section
open GlobalTheory GlobalTheory.TamCnt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.TamCnt.exists_int_mul_unif_pow (v : HeightOneSpectrum (𝓞 F)) {π : 𝓞 F} (hπ : π ∈ v.asIdeal)
    (hπ2 : π ∉ v.asIdeal ^ 2) {k : ℕ} {t : 𝓞 F} (ht : t ∈ v.asIdeal ^ k) :
    ∃ b ∈ v.adicCompletionIntegers F, algebraMap F (Fv F v) (t : F) = b * algebraMap F (Fv F v) (π : F) ^ k := by sorry
