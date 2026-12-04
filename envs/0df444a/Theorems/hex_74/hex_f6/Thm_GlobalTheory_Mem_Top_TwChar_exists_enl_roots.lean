-- Prove2me | Theorems.hex_74.hex_f6.Thm_GlobalTheory_Mem_Top_TwChar_exists_enl_roots
-- name    : GlobalTheory.Mem.Top.TwChar.exists_enl_roots
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:48:35.375482+00:00
-- url     : https://prove2.me/theorems/74f6a610-499a-57e8-aec4-cd9d025e22bb
-- title:
--   Tw Char: exists enl roots
-- statement:
--   The Tw Char construction uses the exists enl roots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NotMemSqOfRamificationIdx.lean#L312-L330
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NotMemSqOfRamificationIdx.lean#L312-L330

import Mathlib
import Definitions.hex_4f.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AmbientBaseHeq
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RationalRootsDef
import Definitions.hex_ff.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToMapSurj
import Definitions.hex_e3.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TupTiedOfMuIs
import Definitions.hex_74.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedPlaceIndexMemFirstPairOfCompatibleChoice
import Definitions.hex_6e.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TupTiedOfMuIsW
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsNormPrimeIffInertiaDegEqOneAndFiniteRamified
import Definitions.hex_f2.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuationPowSubPowLt
import Definitions.hex_0e.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotMemSqOfRamificationIdx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top NumberField IsDedekindDomain
open Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.HeckeGal GlobalTheory.GalToHecke
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.TwChar
attribute [local instance 10000] torsionFree_field
variable {B B' : Base}

theorem GlobalTheory.Mem.Top.TwChar.exists_enl_roots (T : TwDat B) (S : Finset ℂ) (hS : ∀ z ∈ S, IsAlgebraic ℚ z) :
    ∃ B' : Base, Enl B B' ∧ (∀ z ∈ S, ∃ x : B'.LL, B'.embLL x = z) ∧
      ∀ (w : B.places.Pl) (z : ℂ), z ^ B.places.resChar w ^ T.k w = 1 → ∃ x : B'.LL, B'.embLL x = z := by sorry
