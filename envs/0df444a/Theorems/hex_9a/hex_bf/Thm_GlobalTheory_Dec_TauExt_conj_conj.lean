-- Prove2me | Theorems.hex_9a.hex_bf.Thm_GlobalTheory_Dec_TauExt_conj_conj
-- name    : GlobalTheory.Dec.TauExt.conj_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:38:08.982948+00:00
-- url     : https://prove2.me/theorems/9abf608f-2555-5a5d-8678-fbadfe5e0990
-- title:
--   Tau Ext: conj conj
-- statement:
--   The Tau Ext construction uses the conj conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/KTypeExtendsHolomorphicComplexifiedK.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/KTypeExtendsHolomorphicComplexifiedK.lean#L22-L23

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_c8.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HolomorphicExtensionCompactRepStatement
import Definitions.hex_8a.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EqZeroOnKCOfEqZeroOnKsetStatement
import Definitions.hex_61.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowestWeightVectorFixedByLowerUnitriangularStatement
import Definitions.hex_7e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_KTypeExtendsHolomorphicComplexifiedK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.Dec GlobalTheory.Dec.TauExt
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.Dec.TauExt.conj_conj (a : Matrix (Fin n) (Fin n) ℂ) : (a.map star).map star = a := by sorry
