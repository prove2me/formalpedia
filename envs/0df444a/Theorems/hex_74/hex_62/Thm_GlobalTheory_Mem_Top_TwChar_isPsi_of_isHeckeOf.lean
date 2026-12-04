-- Prove2me | Theorems.hex_74.hex_62.Thm_GlobalTheory_Mem_Top_TwChar_isPsi_of_isHeckeOf
-- name    : GlobalTheory.Mem.Top.TwChar.isPsi_of_isHeckeOf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:53:54.510658+00:00
-- url     : https://prove2.me/theorems/74626f94-7355-5f7b-beea-8da7e3f2fd77
-- title:
--   Tw Char: is Psi of is Hecke Of
-- statement:
--   The Tw Char construction uses the is Psi of is Hecke Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NotMemSqOfRamificationIdx.lean#L92-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NotMemSqOfRamificationIdx.lean#L92-L130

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

theorem GlobalTheory.Mem.Top.TwChar.isPsi_of_isHeckeOf {R : Ranks} {H : Formalism.BasicNotions.Host R} {Ω : Type} [Field Ω] [Algebra H.E Ω] [IsAlgClosure H.E Ω]
    {cc : Ω ≃+* Ω} (hcc : IsCMConjOm H.E Ω cc) {art : Ideles H.E →* Gab H.E Ω} (ha : IsGlobalArtin art)
    {r : G H.E Ω →* ℂˣ} {χ : HChar H.E} (h : IsHeckeOf art r χ) {l k : ℕ} (hl : l.Prime) {Q : Finset (PlE H)} {S : Set ℕ}
    (hanti : AntiHom cc r) (hord : ∀ g, r g ^ l ^ k = 1) (hram : RamExactly r (↑Q : Set (PlE H)))
    (hdec : ∀ v ∈ placesOver H.E l, ∀ A : ValuationSubring Ω, IsPlaceOver A v → ∀ σ ∈ Dec (F := H.E) A, r σ = 1)
    (hQ : ∀ P ∈ Q, IsSplitPl H P ∧ P.asIdeal.inertiaDeg ℤ = 1 ∧ eWL H.E P = 1)
    (hS : ∀ P ∈ Q, ∀ p ∈ S, p.Prime → P ∉ placesOver H.E p) :
    IsPsi (H := H) l Q χ ∧ χ.OrderDvd (l ^ k) ∧ Chr.IsTwist H S χ := by sorry
