-- Prove2me | Theorems.hex_87.hex_25.Thm_GlobalTheory_UniLevelIndex_coprime_prod_pow_sub_one
-- name    : GlobalTheory.UniLevelIndex.coprime_prod_pow_sub_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:51:22.875698+00:00
-- url     : https://prove2.me/theorems/87257209-5348-5cc9-b745-adfb34d9be73
-- title:
--   Uni Level Index: coprime prod pow sub one
-- statement:
--   The Uni Level Index construction uses the coprime prod pow sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RelIndexLevelUnipotentCoprimePrime.lean#L28-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RelIndexLevelUnipotentCoprimePrime.lean#L28-L38

import Mathlib
import Definitions.hex_60.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceHeckeOperatorScalarOnSpherical
import Definitions.hex_d1.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryFiniteAdelesSplitPlaceDecomposition
import Definitions.hex_18.hex_a5.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsLevel
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_e3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PinsCardIndexRanks
import Definitions.hex_17.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelIndexLevelUnipotentCoprimePrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.L2
open Formalism.AUTREP (GAf)
noncomputable section
open GlobalTheory GlobalTheory.UniLevelIndex
open IsDedekindDomain.HeightOneSpectrum

theorem GlobalTheory.UniLevelIndex.coprime_prod_pow_sub_one {q p : ℕ} (n : ℕ) (hp : p.Prime) (hpq : p ∣ q) (hq : 0 < q) :
    Nat.Coprime (∏ i : Fin n, (q ^ (n - i) - 1)) p := by sorry
