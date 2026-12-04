-- Prove2me | Theorems.hex_d4.hex_c0.Thm_GlobalTheory_Published_HolomorphicDiscreteSeries_of_holOK
-- name    : GlobalTheory.Published.HolomorphicDiscreteSeries.of_holOK
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T08:12:49.658861+00:00
-- url     : https://prove2.me/theorems/d4c0ea72-20c3-5671-b8f5-fdbc01b46a50
-- title:
--   Holomorphic Discrete Series: of hol OK
-- statement:
--   The Holomorphic Discrete Series construction uses the of hol OK property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/HolomorphicDiscreteSeries.lean#L282-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/HolomorphicDiscreteSeries.lean#L282-L286

import Mathlib
import Definitions.hex_a8.hex_3d.Def_Formalism_LocalToGlobal_HeckeThetaElements_IsHeckeElt
import Definitions.hex_13.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfInnerSmooth
import Definitions.hex_59.hex_09.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HolomorphicDiscreteSeries
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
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
open Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants Formalism.L2.Theta
open GlobalTheory GlobalTheory.Published

theorem GlobalTheory.Published.HolomorphicDiscreteSeries.of_holOK (hp : HolomorphicDiscreteSeries) {p q : ℕ} {κ : Fin p ⊕ Fin q → ℤ}
    (h : Formalism.L2.NTheta.HolOK p q κ) {n : ℕ} {lam : Fin n → ℝ} {ε : Fin n → Bool}
    (he : IsEnum (Formalism.L2.NTheta.holPar p q κ) lam ε) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hσ : IsDS ε lam σ) : GlobalTheory.HolDS.IsLowestWeightOver ε lam σ := by sorry
