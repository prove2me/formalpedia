-- Prove2me | Theorems.hex_83.hex_9a.Thm_GlobalTheory_ExtRep_exists_ext_mem
-- name    : GlobalTheory.ExtRep.exists_ext_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:56:07.332353+00:00
-- url     : https://prove2.me/theorems/839a2c38-a3c5-5b90-a5cc-1be2f703c552
-- title:
--   Ext Rep: exists ext mem
-- statement:
--   The Ext Rep construction uses the exists ext mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsExtremalUnitVectorSameHighestImage.lean#L51-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsExtremalUnitVectorSameHighestImage.lean#L51-L79

import Mathlib
import Definitions.hex_5e.hex_ae.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsChosenExtremalVector
import Definitions.hex_de.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExtremalNegativeSets
import Definitions.hex_51.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemUJsetOfKset
import Definitions.hex_e0.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsKStableOfMemLowKSub
import Definitions.hex_1a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExtremalUnitVectorSameHighestImage
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.S Formalism.IndefR.FWT Matrix
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.ExtRep
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem GlobalTheory.ExtRep.exists_ext_mem (hσ : IsURepOn (UJset ε) σ) {lam : Fin n → ℝ} (U : Submodule ℂ H)
    [FiniteDimensional ℂ U] (hU : IsKStableOn ε σ U) (hle : U ≤ lowKSub ε lam σ) {x : H} (hx : x ∈ U)
    (h0 : x ≠ 0) : ∃ u ∈ U, u ≠ 0 ∧
      IsWtOn (Formalism.REAL.Kset ε) σ (fun a => Formalism.QuantumDeterminants.lowK ε lam (revNeg ε a)) u := by sorry
