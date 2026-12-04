-- Prove2me | Theorems.hex_bf.hex_5f.Thm_GlobalTheory_Mem_Top_TwChar_pickChar_spec
-- name    : GlobalTheory.Mem.Top.TwChar.pickChar_spec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:49:41.081731+00:00
-- url     : https://prove2.me/theorems/bf5f9970-1274-598b-8e7d-77a69ec9963b
-- title:
--   Tw Char: pick Char spec
-- statement:
--   The Tw Char construction uses the pick Char spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NotMemSqOfRamificationIdx.lean#L172-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NotMemSqOfRamificationIdx.lean#L172-L191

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
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host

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
variable {D : D7} {art : Ideles D.host.E →* Gab D.host.E D.nd.Om} {i : D.ntw.Tw} {A Q : Finset (PlE D.host)} {k : ℕ}
  {ψ : D.ntw.RCG i Q →* (D.ntw.Ok i k)ˣ}

theorem GlobalTheory.Mem.Top.TwChar.pickChar_spec (ha : IsGlobalArtin art) (h : BlochKatoReduction.Gen.PsiOk i A Q k ψ) (ι : RootIso D i k) {S : Set ℕ}
    (hS : ∀ p ∈ S, p.Prime → placesOver D.host.E p ⊆ ↑A) :
    ReadsPick art i Q k ψ ι (pickChar ha h ι) ∧ FrobPick i Q k ψ ι (pickChar ha h ι) ∧
      IsPsi (H := D.host) (D.ntw.l i) Q (pickChar ha h ι) ∧ (pickChar ha h ι).OrderDvd (D.ntw.l i ^ k) ∧
      Chr.IsTwist D.host S (pickChar ha h ι) := by sorry
