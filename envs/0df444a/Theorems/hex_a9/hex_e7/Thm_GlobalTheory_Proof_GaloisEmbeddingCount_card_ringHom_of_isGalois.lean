-- Prove2me | Theorems.hex_a9.hex_e7.Thm_GlobalTheory_Proof_GaloisEmbeddingCount_card_ringHom_of_isGalois
-- name    : GlobalTheory.Proof.GaloisEmbeddingCount.card_ringHom_of_isGalois
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:26:16.959086+00:00
-- url     : https://prove2.me/theorems/a9e7ceaf-7046-5b58-b9ca-47677ca59393
-- title:
--   Galois Embedding Count: card ring Hom of is Galois
-- statement:
--   The Galois Embedding Count construction uses the card ring Hom of is Galois property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GaloisEmbeddingCount.lean#L10-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GaloisEmbeddingCount.lean#L10-L16

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_87.hex_2a.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerRankVanishing
import Definitions.hex_82.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisEmbeddingCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction GlobalTheory.IndefiniteRowSideFullHecke.LengthValuationTwists
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.GaloisEmbeddingCount

theorem GlobalTheory.Proof.GaloisEmbeddingCount.card_ringHom_of_isGalois (E F : Type) [Field E] [NumberField E] [IsGalois ℚ E] [Field F]
    (φ : E →+* F) : Nat.card (E →+* F) = Module.finrank ℚ E := by sorry
