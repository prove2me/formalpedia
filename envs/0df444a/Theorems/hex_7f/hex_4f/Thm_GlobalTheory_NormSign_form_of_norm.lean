-- Prove2me | Theorems.hex_7f.hex_4f.Thm_GlobalTheory_NormSign_form_of_norm
-- name    : GlobalTheory.NormSign.form_of_norm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:38:46.259477+00:00
-- url     : https://prove2.me/theorems/7f4f59e9-0f80-549a-ab1e-a27e0dc330ce
-- title:
--   Norm Sign: form of norm
-- statement:
--   The Norm Sign construction uses the form of norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRealSubfieldNegativeTwoPlacesNormEverywher.lean#L17-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRealSubfieldNegativeTwoPlacesNormEverywher.lean#L17-L55

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_dd.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalIffEtaProd
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdeleEquivOfLocal
import Definitions.hex_b4.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsTensorFiniteAdeleEquiv
import Definitions.hex_08.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBaseElementNegativeAtTwoEmbeddingsStatement
import Definitions.hex_8a.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdeleSqSubMulSqStatement
import Definitions.hex_6b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealSubfieldNegativeTwoPlacesNormEverywher
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
open IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.NormSign

theorem GlobalTheory.NormSign.form_of_norm {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
    (hrank : Module.finrank K L = 2) (σ : L →+* L) (hσK : ∀ x : K, σ (algebraMap K L x) = algebraMap K L x)
    {t : L} {δ : K} (ht0 : t ≠ 0) (hσt : σ t = -t) (htt : t * t = algebraMap K L δ)
    (v : HeightOneSpectrum (𝓞 K)) {h : K} (h0 : h ≠ 0)
    (hz : ∃ z : v.adicCompletion K ⊗[K] L, Algebra.norm (v.adicCompletion K) z = algebraMap K (v.adicCompletion K) h) :
    ∃ x y : v.adicCompletion K, x ^ 2 - algebraMap K (v.adicCompletion K) δ * y ^ 2 =
      algebraMap K (v.adicCompletion K) h := by sorry
