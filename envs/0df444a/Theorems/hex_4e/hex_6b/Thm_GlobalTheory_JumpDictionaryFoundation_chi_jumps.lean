-- Prove2me | Theorems.hex_4e.hex_6b.Thm_GlobalTheory_JumpDictionaryFoundation_chi_jumps
-- name    : GlobalTheory.JumpDictionaryFoundation.chi_jumps
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:13:51.585112+00:00
-- url     : https://prove2.me/theorems/4e6b70b8-557f-5215-9c8a-d4a33667fdfa
-- title:
--   Jump Dictionary Foundation: chi jumps
-- statement:
--   The Jump Dictionary Foundation construction uses the chi jumps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/JumpDictCrysAtOfWeights.lean#L321-L367
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/JumpDictCrysAtOfWeights.lean#L321-L367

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

theorem GlobalTheory.JumpDictionaryFoundation.chi_jumps (hG : AlgebraicCharacter_at D) (hC : GlobalTheory.TwSys.Cheb) (hB : BlockCharParam D)
    (i : D.nd.Loc) (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i))
    (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ D.R.t) :
    Br.IsdRW D.loc D.nbr i w hw (chiGL D i k) ∧
    ∀ (τ : LocEmb D i w hw) (ρ : D.what₂.Tau) (b : Bool), cxEmb D i w hw τ = embOver D ρ b →
      JumpsAre D i w hw (chiGL D i k) τ {firstJump D i ρ b + ((k : ℚ) - 1)} := by sorry
