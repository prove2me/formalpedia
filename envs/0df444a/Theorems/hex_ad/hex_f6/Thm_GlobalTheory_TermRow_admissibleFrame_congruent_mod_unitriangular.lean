-- Prove2me | Theorems.hex_ad.hex_f6.Thm_GlobalTheory_TermRow_admissibleFrame_congruent_mod_unitriangular
-- name    : GlobalTheory.TermRow.admissibleFrame_congruent_mod_unitriangular
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:42:06.78908+00:00
-- url     : https://prove2.me/theorems/adf6b945-b2e8-57a8-9025-2d7b3e7d40a2
-- title:
--   Term Row: admissible Frame congruent mod unitriangular
-- statement:
--   The Term Row construction uses the admissible Frame congruent mod unitriangular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowLatticeTermAdaptedNormalForm.lean#L149-L360
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowLatticeTermAdaptedNormalForm.lean#L149-L360

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_13.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagFramesSameGradedDefinitePartLatticeEq
import Definitions.hex_48.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RatIota
import Definitions.hex_be.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticeTermAdaptedNormalForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions
open GlobalTheory GlobalTheory.TermRow
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem GlobalTheory.TermRow.admissibleFrame_congruent_mod_unitriangular {T T' : E} (G : Formalism.MainNotions.S.Lat.LFlag S r T) (G' : Formalism.MainNotions.S.Lat.LFlag S r T') (hT : T ≠ 0)
    (hT' : T' ≠ 0) (𝔡 : Ideal (𝓞 E)) (h𝔡 : 𝔡 ≠ ⊥) (Λ : Submodule (𝓞 E) S.V) (g : ℕ) (f' : Fin r → S.V)
    (hfe' : ∀ a b, S.hT (f' a) (G'.fl.e b) = if a = b then 1 else 0)
    (hval' : ∀ c, ∀ y ∈ Λ, S.hT (f' c) y ∈ (aaI 𝔡 c : Submodule (𝓞 E) E))
    (hmem : ∀ a, ∀ x ∈ aaI 𝔡 a, x • G.fl.e a ∈ Λ) (hz : G.fl.z ∈ Λ)
    (hmem' : ∀ a, ∀ x ∈ aaI 𝔡 a, x • G'.fl.e a ∈ Λ) (hz' : G'.fl.z ∈ Λ)
    (hframe' : GlobalTheory.HermLat.IsFrame (GlobalTheory.TypeAsm.frF G'.fl hT') Λ (fun a => (aaI 𝔡 a : Submodule (𝓞 E) E)))
    (hconv' : Formalism.MainNotions.S.Lat.IsFixedConv Λ g G') (hadm : Formalism.MainNotions.S.Lat.IsAdmissible Λ g G G') :
    GlobalTheory.HermLat.IsAdm (GlobalTheory.TypeAsm.frF G.fl hT) (GlobalTheory.TypeAsm.frF G'.fl hT') Λ (g : 𝓞 E) := by sorry
