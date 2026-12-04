-- Prove2me | Theorems.hex_d5.hex_2e.Thm_GlobalTheory_IntTerm_defLat_eq_pairLat
-- name    : GlobalTheory.IntTerm.defLat_eq_pairLat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T19:17:13.725151+00:00
-- url     : https://prove2.me/theorems/d52ef5e4-2e51-5572-9c01-870711db67aa
-- title:
--   Int Term: def Lat eq pair Lat
-- statement:
--   The Int Term construction uses the def Lat eq pair Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/PrimInIffSubsingleton.lean#L182-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/PrimInIffSubsingleton.lean#L182-L208

import Mathlib
import Definitions.hex_83.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MulVecMemLatMap
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.IntTerm
variable {E : Type} [Field E]
variable [NumberField E] {σ : E →+* E} {n r g : ℕ} {J s : Matrix (Fin n) (Fin n) E}
  {P P' A B C : Matrix (Fin n) (Fin (r + 1)) E} {u v : Matrix (Fin (r + 1)) (Fin (r + 1)) E}
  {Λ Λ' Λ'' M : Submodule (𝓞 E) (Fin n → E)} {T T' : E}

theorem GlobalTheory.IntTerm.defLat_eq_pairLat (hg : g ≠ 0) (hP : PrimIn (frameLat P) Λ) (hu : u ∈ UO E r)
    (h : Cong g Λ (P * u) P') : defLat g Λ P P' = pairLat g (P * u) P' := by sorry
