-- Prove2me | Theorems.hex_b0.hex_1c.Thm_GlobalTheory_UniLevelIndex_res_toVS_eq_one_iff
-- name    : GlobalTheory.UniLevelIndex.res_toVS_eq_one_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:51:30.146671+00:00
-- url     : https://prove2.me/theorems/b01cedb7-1478-5104-85c9-43b75aa687e3
-- title:
--   Uni Level Index: res to VS eq one iff
-- statement:
--   The Uni Level Index construction uses the res to VS eq one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RelIndexLevelUnipotentCoprimePrime.lean#L93-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RelIndexLevelUnipotentCoprimePrime.lean#L93-L96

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
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
local notation3 "L⁺" => NumberField.maximalRealSubfield L
variable (v : HeightOneSpectrum (𝓞 (NumberField.maximalRealSubfield L)))

theorem GlobalTheory.UniLevelIndex.res_toVS_eq_one_iff (x : (v.adicCompletionIntegers L⁺).toSubring) :
    IsLocalRing.residue (v.adicCompletionIntegers L⁺) (toVS v x) = 1 ↔ Valued.v ((x : v.adicCompletion L⁺) - 1) < 1 := by sorry
