-- Prove2me | Theorems.hex_d7.hex_8b.Thm_GlobalTheory_KFinSep_finAlg_dense
-- name    : GlobalTheory.KFinSep.finAlg_dense
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T16:20:10.743445+00:00
-- url     : https://prove2.me/theorems/d78b040c-f26f-588f-ba0c-b22603f9ae66
-- title:
--   KFin Sep: fin Alg dense
-- statement:
--   The KFin Sep construction uses the fin Alg dense property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqZeroOfOrthKfin.lean#L98-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqZeroOfOrthKfin.lean#L98-L106

import Mathlib
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_ac.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoefExtendsHolomorphically
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfOrthKfin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum
open scoped InnerProductSpace Topology
noncomputable section
open GlobalTheory GlobalTheory.KFinSep
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.KFinSep.finAlg_dense (ε : Fin n → Bool) : (finAlg ε).topologicalClosure = ⊤ := by sorry
