-- Prove2me | Theorems.hex_5e.hex_65.Thm_P2M_GlobalTheory_JumpDictionaryFoundation_fullPar_eq__198775157b4a
-- name    : P2M_GlobalTheory_JumpDictionaryFoundation_fullPar_eq__198775157b4a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:09:13.493067+00:00
-- url     : https://prove2.me/theorems/5e65b372-49e0-5127-b6f3-e9ffd22432b3
-- title:
--   P2 M Global Theory Jump Dictionary Foundation full Par eq  198775157b4a: P2 M Global Theory Jump Dictionary Foundation full Par eq  198775157b4a
-- statement:
--   The P2 M Global Theory Jump Dictionary Foundation full Par eq  198775157b4a construction uses the P2 M Global Theory Jump Dictionary Foundation full Par eq  198775157b4a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/JumpDictCrysAtOfWeights.lean#L492-L497
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/JumpDictCrysAtOfWeights.lean#L492-L497

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_04.hex_16.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_JumpDictionary
import Definitions.hex_0c.hex_6b.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_PrimeTypeRows
import Definitions.hex_0a.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BlockComplementLattice
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsNormPrimeIffInertiaDegEqOneAndFiniteRamified
import Definitions.hex_00.hex_87.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_TwistedGLEmbedding
import Definitions.hex_39.hex_f4.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_DeterminantInTorus
import Definitions.hex_e2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JumpDictCrysAtOfWeights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.IndefiniteRowSideFullHecke.JumpDictionary
open GlobalTheory GlobalTheory.JumpDictionaryFoundation
variable (D : D7)

theorem P2M_GlobalTheory_JumpDictionaryFoundation_fullPar_eq__198775157b4a {R : Ranks} (P : HCParam R) (j : Fin R.m) :
    GlobalTheory.IndefiniteRowSideFullHecke.TwistedGLEmbedding.fullPar P j = param P j := by sorry

alias «GlobalTheory».«JumpDictionaryFoundation».«fullPar_eq'» := P2M_GlobalTheory_JumpDictionaryFoundation_fullPar_eq__198775157b4a
