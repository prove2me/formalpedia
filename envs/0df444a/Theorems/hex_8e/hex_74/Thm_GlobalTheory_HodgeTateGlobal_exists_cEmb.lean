-- Prove2me | Theorems.hex_8e.hex_74.Thm_GlobalTheory_HodgeTateGlobal_exists_cEmb
-- name    : GlobalTheory.HodgeTateGlobal.exists_cEmb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:05:25.806489+00:00
-- url     : https://prove2.me/theorems/8e74853f-73d8-5b27-a8d1-6d9858cd424a
-- title:
--   Hodge Tate Global: exists c Emb
-- statement:
--   The Hodge Tate Global construction uses the exists c Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHomogeneousAevalOfWeighted.lean#L196-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHomogeneousAevalOfWeighted.lean#L196-L206

import Mathlib
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_33.hex_a2.Def_Formalism_SharpRestriction_Divisibility_WeightThresholdDefs
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_2f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEmbCompEq
import Definitions.hex_23.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPowerEmbeddingStatement
import Definitions.hex_98.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousAevalOfWeighted
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer
open Formalism.BasicNotions.DivX (md)
open GlobalTheory GlobalTheory.HodgeTateGlobal
variable {D : D7}
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.HodgeTateGlobal.exists_cEmb (jc : KW p →+* ℂ) (τ : Emb D p) (τ₀ : D.what₂.Tau)
    (h : jc.comp τ = D.host.emb (toGG D (Sum.inr τ₀))) :
    ∃ τ' : Emb D p, jc.comp τ' = tauEmb D τ₀ ∧ τ = cEmb D τ' := by sorry
