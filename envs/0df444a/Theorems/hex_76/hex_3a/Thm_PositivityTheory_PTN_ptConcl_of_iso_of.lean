-- Prove2me | Theorems.hex_76.hex_3a.Thm_PositivityTheory_PTN_ptConcl_of_iso_of
-- name    : PositivityTheory.PTN.ptConcl_of_iso_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T13:50:53.594074+00:00
-- url     : https://prove2.me/theorems/763a472a-608f-5ff1-a066-6d243e8d2053
-- title:
--   PTN: pt Concl of iso of
-- statement:
--   The PTN construction uses the pt Concl of iso of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/PoitouTateDuality/PtConclOfIsoOf.lean#L22-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/PoitouTateDuality/PtConclOfIsoOf.lean#L22-L103

import Mathlib
import Definitions.hex_43.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GelfandSpectralNormalisation_NormalisedInvariants_PTConclAt
import Definitions.hex_03.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NineTermExactIff
import Definitions.hex_5f.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaloisGroupTransportIsomorphismStatement
import Definitions.hex_14.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RingIsomorphismTransportsPlacesStatement
import Definitions.hex_35.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TotallyComplexOfRingEquivStatement
import Definitions.hex_36.hex_bb.Def_Development_WeilBound_CoreStatements_PublishedTheorems_PoitouTateDuality_PtfsHyp
import Definitions.hex_a8.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RingEquivTransportsDecompositionStatement
import Definitions.hex_c3.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InertiaQuotientTransportStatement
import Definitions.hex_b6.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RingEquivCyclotomicCharacterStatement
import Definitions.hex_84.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RingEquivTransportsInertiaStatement
import Definitions.hex_66.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RingEquivTransportsResidueStatement
import Definitions.hex_7a.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PoitouTateSequenceTransportStatement
import Definitions.hex_4b.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateShafarevichTransportStatement
import Definitions.hex_d6.hex_3f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_PoitouTateDuality_PtConclOfIsoOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Representation Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.Published GlobalTheory.Published.PoitouTate PositivityTheory.PoitouTateConclusion GlobalTheory.CompanionTheory.PTIso
open PositivityTheory PositivityTheory.PTN

theorem PositivityTheory.PTN.ptConcl_of_iso_of (hL : PositivityTheory.PTN.LocHyp) : ∀ (F Ω F' Ω' : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] [Field F'] [NumberField F'] [Field Ω'] [Algebra F' Ω'] [IsAlgClosure F' Ω'] (e : F ≃+* F') (E : Ω ≃+* Ω'), (∀ x : F, E (algebraMap F Ω x) = algebraMap F' Ω' (e x)) → PTConclAt F' Ω' → PTConclAt F Ω := by sorry
