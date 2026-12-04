-- Prove2me | Theorems.hex_61.hex_97.Thm_P2M_GlobalTheory_UniLevelIndex_residue_eq_zero_iff__9af7069b6803
-- name    : P2M_GlobalTheory_UniLevelIndex_residue_eq_zero_iff__9af7069b6803
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:31:27.004624+00:00
-- url     : https://prove2.me/theorems/6197dcb4-2721-5548-8554-5093e3893ede
-- title:
--   P2 M Global Theory Uni Level Index residue eq zero iff  9af7069b6803: P2 M Global Theory Uni Level Index residue eq zero iff  9af7069b6803
-- statement:
--   The P2 M Global Theory Uni Level Index residue eq zero iff  9af7069b6803 construction uses the P2 M Global Theory Uni Level Index residue eq zero iff  9af7069b6803 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RelIndexLevelUnipotentCoprimePrime.lean#L84-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RelIndexLevelUnipotentCoprimePrime.lean#L84-L87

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

theorem P2M_GlobalTheory_UniLevelIndex_residue_eq_zero_iff__9af7069b6803 (x : v.adicCompletionIntegers L⁺) :
    IsLocalRing.residue (v.adicCompletionIntegers L⁺) x = 0 ↔ Valued.v (x : v.adicCompletion L⁺) < 1 := by sorry

alias «GlobalTheory».«UniLevelIndex».«residue_eq_zero_iff'» := P2M_GlobalTheory_UniLevelIndex_residue_eq_zero_iff__9af7069b6803
