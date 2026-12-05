-- Prove2me | Theorems.hex_d8.hex_1a.Thm_P2M_GlobalTheory_LiftLevel_cong_of_redFn__15bda6d26c14
-- name    : P2M_GlobalTheory_LiftLevel_cong_of_redFn__15bda6d26c14
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:48:49.459338+00:00
-- url     : https://prove2.me/theorems/d81ab0e5-8132-5cda-9a0f-f60b0cdfebde
-- title:
--   P2 M Global Theory Lift Level cong of red Fn  15bda6d26c14: P2 M Global Theory Lift Level cong of red Fn  15bda6d26c14
-- statement:
--   The P2 M Global Theory Lift Level cong of red Fn  15bda6d26c14 construction uses the P2 M Global Theory Lift Level cong of red Fn  15bda6d26c14 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelCharacterEmbeddingCompat.lean#L141-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelCharacterEmbeddingCompat.lean#L141-L147

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_37.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFormsFiniteDimensionalOf
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThProps
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_be.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfOfBasePins
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompletedLatticeEqAdelicCompletionAndGram
import Definitions.hex_04.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCharacterEmbeddingCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LiftLevel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}

theorem P2M_GlobalTheory_LiftLevel_cong_of_redFn__15bda6d26c14 {β : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)} {Λ : Submodule (𝓞 E) (Fin n → E)}
    (hβ : IsFrame β Λ) {x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)} (hx : x ∈ St β) {M : ℕ} {I J : Ideal (𝓞 E)}
    (hI : Squarefree I) (hIJ : I * J = Ideal.span {(M : 𝓞 E)})
    (h : ∀ PP : Pl E, I ≤ PP.asIdeal → redFn β PP x = 1) {b : 𝓞 E} (hb : b ∈ J) :
    ∀ z ∈ Formalism.L2.Herm.hatL (F := F) Λ, ∃ w ∈ Formalism.L2.Herm.hatL (F := F) Λ,
      x.1 *ᵥ (fun i => (oToS F E b).1 * z i) - (fun i => (oToS F E b).1 * z i) = M • w := by sorry

alias «GlobalTheory».«LiftLevel».«cong_of_redFn'» := P2M_GlobalTheory_LiftLevel_cong_of_redFn__15bda6d26c14
