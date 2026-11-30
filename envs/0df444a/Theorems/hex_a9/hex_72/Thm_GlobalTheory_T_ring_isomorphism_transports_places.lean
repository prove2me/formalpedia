-- Prove2me | Theorems.hex_a9.hex_72.Thm_GlobalTheory_T_ring_isomorphism_transports_places
-- name    : GlobalTheory.T.ring_isomorphism_transports_places
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T20:56:41.463031+00:00
-- url     : https://prove2.me/theorems/a972178a-3c18-4ae0-8047-0dc5cef639cd
-- title:
--   T: ring isomorphism transports places
-- statement:
--   The T construction uses the ring isomorphism transports places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RingIsomorphismTransportsPlacesStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RingIsomorphismTransportsPlacesStatement.lean#L8-L9

import Mathlib
import Definitions.hex_05.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RingIsomorphismTransportsPlaces
import Mathlib
import Definitions.hex_43.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GelfandSpectralNormalisation_NormalisedInvariants_PTConclAt
import Definitions.hex_03.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NineTermExactIff
import Definitions.hex_14.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RingIsomorphismTransportsPlacesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Representation Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.Published GlobalTheory.Published.PoitouTate PositivityTheory.PoitouTateConclusion GlobalTheory.CompanionTheory.PTIso
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ring_isomorphism_transports_places : ∀ (F F' : Type) [Field F] [NumberField F] [Field F'] [NumberField F'] (e : F ≃+* F'), ∃ (eO : 𝓞 F ≃+* 𝓞 F') (eV : HeightOneSpectrum (𝓞 F) ≃ HeightOneSpectrum (𝓞 F')), (∀ x : 𝓞 F, ((eO x : 𝓞 F') : F') = e (x : F)) ∧ (∀ (v : HeightOneSpectrum (𝓞 F)) (x : 𝓞 F), x ∈ v.asIdeal ↔ eO x ∈ (eV v).asIdeal) ∧ (∀ (v : HeightOneSpectrum (𝓞 F)) (x : 𝓞 F), x ∈ v.asIdeal ^ 2 ↔ eO x ∈ (eV v).asIdeal ^ 2) ∧ ∀ v : HeightOneSpectrum (𝓞 F), normV (eV v) = normV v := by sorry
