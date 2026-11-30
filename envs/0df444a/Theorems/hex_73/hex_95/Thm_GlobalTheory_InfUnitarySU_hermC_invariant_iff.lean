-- Prove2me | Theorems.hex_73.hex_95.Thm_GlobalTheory_InfUnitarySU_hermC_invariant_iff
-- name    : GlobalTheory.InfUnitarySU.hermC_invariant_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:08:31.15013+00:00
-- url     : https://prove2.me/theorems/7395648e-c2cc-580c-89c4-5d8491cd62d5
-- title:
--   Inf Unitary SU: herm C invariant iff
-- statement:
--   The Inf Unitary SU construction uses the herm C invariant iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanSpecialUnitaryIso.lean#L48-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanSpecialUnitaryIso.lean#L48-L58

import Mathlib
import Definitions.hex_e8.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarProd
import Definitions.hex_dc.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdelicSplit
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_6d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanSpecialUnitaryIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published GlobalTheory.TamUnf
noncomputable section
open ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory GlobalTheory.InfUnitarySU
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.InfUnitarySU.hermC_invariant_iff (τ : E →+* ℂ) (G : Matrix (Fin r) (Fin r) E) (M : Matrix (Fin r) (Fin r) ℂ) :
    (∀ u w, hermC τ G (M *ᵥ u) (M *ᵥ w) = hermC τ G u w) ↔ Mᴴ * Gᵀ.map τ * M = Gᵀ.map τ := by sorry
