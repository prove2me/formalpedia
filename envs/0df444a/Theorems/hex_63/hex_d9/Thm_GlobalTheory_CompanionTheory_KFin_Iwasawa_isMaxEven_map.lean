-- Prove2me | Theorems.hex_63.hex_d9.Thm_GlobalTheory_CompanionTheory_KFin_Iwasawa_isMaxEven_map
-- name    : GlobalTheory.CompanionTheory.KFin.Iwasawa.isMaxEven_map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:35:14.365289+00:00
-- url     : https://prove2.me/theorems/63d95a91-e68b-5263-a5d6-63728bc0ddb2
-- title:
--   Iwasawa: is Max Even map
-- statement:
--   The Iwasawa construction uses the is Max Even map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MaxEvenLatticeFlagTransitiveLocal.lean#L30-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MaxEvenLatticeFlagTransitiveLocal.lean#L30-L47

import Mathlib
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_31.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MaxEvenLatticeFlagTransitiveLocal
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.KFin
open Formalism.UG (cT)
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KFin GlobalTheory.CompanionTheory.KFin.Iwasawa
variable {R : Type} [CommRing R] (c : R →+* R) (𝔬 : Subring R)

theorem GlobalTheory.CompanionTheory.KFin.Iwasawa.isMaxEven_map {V : Type} [AddCommGroup V] [Module R V] {h : V → V → R} (e : V ≃ₗ[R] V)
    (he : ∀ x y, h (e x) (e y) = h x y) {L : Submodule 𝔬 V} (hL : IsMaxEven c 𝔬 h L) :
    IsMaxEven c 𝔬 h (L.map (e.toLinearMap.restrictScalars 𝔬)) := by sorry
