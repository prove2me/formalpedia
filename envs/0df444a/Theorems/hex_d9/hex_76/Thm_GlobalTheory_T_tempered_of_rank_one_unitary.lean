-- Prove2me | Theorems.hex_d9.hex_76.Thm_GlobalTheory_T_tempered_of_rank_one_unitary
-- name    : GlobalTheory.T.tempered_of_rank_one_unitary
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:54:09.236194+00:00
-- url     : https://prove2.me/theorems/d976ca8d-f65c-546f-9176-5e60a97d2780
-- title:
--   T: tempered of rank one unitary
-- statement:
--   The T construction uses the tempered of rank one unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TemperedOfRankOneUnitaryStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TemperedOfRankOneUnitaryStatement.lean#L7-L8

import Mathlib
import Definitions.hex_b3.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TemperedOfRankOneUnitary
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_1c.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TemperedOfRankOneUnitaryStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.tempered_of_rank_one_unitary : ∀ (D : D7) (T : GlobalTheory.RowTie.WDTie D.nd D.naut), GlobalTheory.RowTie.RankOneUnitary T → (∀ (a : ℕ) (π : D.naut.CG a), 2 ≤ a → D.naut.csd π → D.naut.ralg π → ∀ w, D.naut.tempered (D.naut.locG π w)) → GlobalTheory.RowCopy.TempCSD D ∧ GlobalTheory.ThetaExh.Tempered D.nd D.naut := by sorry
