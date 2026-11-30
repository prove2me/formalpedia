-- Prove2me | Theorems.hex_61.hex_6e.Thm_GlobalTheory_CompanionTheory_IwaDbl_FrameCore_conj_back
-- name    : GlobalTheory.CompanionTheory.IwaDbl.FrameCore.conj_back
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T00:20:35.397371+00:00
-- url     : https://prove2.me/theorems/616e2b9f-9694-5f30-902a-2e657bdcdc08
-- title:
--   Frame Core: conj back
-- statement:
--   The Frame Core construction uses the conj back property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/HasIwasawaOfFrame.lean#L62-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/HasIwasawaOfFrame.lean#L62-L66

import Mathlib
import Definitions.hex_9e.hex_32.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LocGram
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_07.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_CharacterAugmentationSubspaceQuotientActionTop
import Definitions.hex_d5.hex_43.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ExistsBasisCols
import Definitions.hex_e9.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_HasIwasawaOfFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.CompanionTheory.IwaDbl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwaDbl GlobalTheory.CompanionTheory.IwaDbl.FrameCore
open Matrix GlobalTheory.WeilM GlobalTheory.CompanionTheory.VacLoc
variable {S : Type} [CommRing S]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.IwaDbl.FrameCore.conj_back (c : S →+* S) {Q' Q₀ : Matrix ι ι S} (B : GL ι S) (hB : cT c B.1 * Q' * B.1 = Q₀) :
    cT c (B⁻¹).1 * Q₀ * (B⁻¹).1 = Q' := by sorry
