-- Prove2me | Theorems.hex_81.hex_d4.Thm_P2M_GlobalTheory_ThK_Dbl_Hgt_lagr_orbit__9eea7ce390be
-- name    : P2M_GlobalTheory_ThK_Dbl_Hgt_lagr_orbit__9eea7ce390be
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T01:26:39.319302+00:00
-- url     : https://prove2.me/theorems/81d4e38a-f8a4-5692-9efc-f8ee881896f8
-- title:
--   P2 M Global Theory Th K Dbl Hgt lagr orbit  9eea7ce390be: P2 M Global Theory Th K Dbl Hgt lagr orbit  9eea7ce390be
-- statement:
--   The P2 M Global Theory Th K Dbl Hgt lagr orbit  9eea7ce390be construction uses the P2 M Global Theory Th K Dbl Hgt lagr orbit  9eea7ce390be property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/HgtWitt.lean#L104-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/HgtWitt.lean#L104-L129

import Mathlib
import Definitions.hex_e9.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_HasIwasawaOfFrame
import Definitions.hex_13.hex_15.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HgtWitt
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.CompanionTheory.IwaDbl GlobalTheory.CompanionTheory.IwaDbl.FrameCore GlobalTheory.CompanionTheory.WittOrbit GlobalTheory.WeilM Matrix
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Hgt
variable {S : Type} [CommRing S] {c : S →ₐ[ℤ] S} {A : Subring S} {ε : S}
variable {β : Type} [Fintype β] [DecidableEq β]

theorem P2M_GlobalTheory_ThK_Dbl_Hgt_lagr_orbit__9eea7ce390be (hc : ∀ z, c (c z) = z) (hs : ∀ z ∈ A, c z ∈ A) {w₀ : S} (hw : w₀ ∈ A)
    (htr : w₀ + c w₀ = 1) {H H' : Matrix β β S} (hH : (H.map c)ᵀ = H) (l : Sˣ) (hHA : ∀ i j, l.1 * H i j ∈ A)
    (hH'A : ∀ i j, H' i j ∈ A) (hHH : (l.1 • H) * H' = 1) (hS : HasSat A β) (y y' : Matrix (β ⊕ β) (β ⊕ β) S)
    (hyy : y' * y = 1) (hy : yᵀ * dbl H * y.map c = dbl H) :
    ∃ k : GL (β ⊕ β) S, k.1ᵀ * dbl H * k.1.map c = dbl H ∧ (∀ i j, k.1 i j ∈ A) ∧ (∀ i j, (k⁻¹).1 i j ∈ A) ∧
      ∃ t : Matrix β β S, k.1 * diagCols (E := S) β = y * diagCols (E := S) β * t := by sorry

alias «GlobalTheory».«ThK».«Dbl».«Hgt».«lagr_orbit'» := P2M_GlobalTheory_ThK_Dbl_Hgt_lagr_orbit__9eea7ce390be
