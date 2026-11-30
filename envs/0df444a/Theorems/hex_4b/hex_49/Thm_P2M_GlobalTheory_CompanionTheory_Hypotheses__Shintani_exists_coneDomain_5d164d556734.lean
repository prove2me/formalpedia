-- Prove2me | Theorems.hex_4b.hex_49.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_coneDomain_5d164d556734
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_coneDomain_5d164d556734
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:01:10.016926+00:00
-- url     : https://prove2.me/theorems/4b49948f-0a89-57e6-b636-551a73cb3854
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani exists cone Domain 5d164d556734: P2 M Global Theory Companion Theory Hypotheses  Shintani exists cone Domain 5d164d556734
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani exists cone Domain 5d164d556734 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani exists cone Domain 5d164d556734 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsShintaniConeDomain.lean#L21-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsShintaniConeDomain.lean#L21-L115

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_35.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CongSubgroup
import Definitions.hex_8e.hex_37.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SimplicialConeTilingStatement
import Definitions.hex_3c.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ShintaniConeDecompositionStatement
import Definitions.hex_53.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_UniqueReducedOrbitRepresentativeStatement
import Definitions.hex_7a.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PlaceApplyStatement
import Definitions.hex_a5.hex_df.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsTotallyPositiveBasisPositiveCoordsStatement
import Definitions.hex_4f.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_TotallyPositiveBasisRatioBoundStatement
import Definitions.hex_dc.hex_51.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteUnitsBoundedEmbeddingRatioStatement
import Definitions.hex_b5.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsShintaniConeDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Cones
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_coneDomain_5d164d556734 : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (𝔣 : Ideal (𝓞 F)), 𝔣 ≠ ⊥ →
    ∃ (ι : Type) (_ : Fintype ι) (r : ι → ℕ) (v : ∀ c, Fin (r c) → F), IsConeDomain 𝔣 r v := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«exists_coneDomain» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_coneDomain_5d164d556734
