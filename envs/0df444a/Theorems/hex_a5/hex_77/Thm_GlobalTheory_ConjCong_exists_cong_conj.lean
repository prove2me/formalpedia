-- Prove2me | Theorems.hex_a5.hex_77.Thm_GlobalTheory_ConjCong_exists_cong_conj
-- name    : GlobalTheory.ConjCong.exists_cong_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:36:48.468355+00:00
-- url     : https://prove2.me/theorems/a577a58f-18f6-58c7-b429-af090165a781
-- title:
--   Conj Cong: exists cong conj
-- statement:
--   The Conj Cong construction uses the exists cong conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsDeeperCongruenceConjIntoCongruence.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsDeeperCongruenceConjIntoCongruence.lean#L10-L13

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_3c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFiniteClass
import Definitions.hex_15.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_CongNatCastEqOneTmul
import Definitions.hex_64.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDeeperCongruenceConjIntoCongruence
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.ConjCong

theorem GlobalTheory.ConjCong.exists_cong_conj : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n N : ℕ) (g : GAf L n), 0 < N → ∃ M : ℕ, 0 < M ∧ ∀ κ, NG.Cong L n (N * M) κ → NG.Cong L n N (g⁻¹ * κ * g) := by sorry
