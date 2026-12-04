-- Prove2me | Theorems.hex_9f.hex_0b.Thm_GlobalTheory_T_goodEigSum_sup_compl_eigSum_eq_top
-- name    : GlobalTheory.T.goodEigSum_sup_compl_eigSum_eq_top
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:41:28.18547+00:00
-- url     : https://prove2.me/theorems/9f0bd11e-4837-55d9-97a1-3dfeb7d3b0df
-- title:
--   T: good Eig Sum sup compl eig Sum eq top
-- statement:
--   The T construction uses the good Eig Sum sup compl eig Sum eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GoodEigSumSupComplEigSumEqTopStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GoodEigSumSupComplEigSumEqTopStatement.lean#L8-L9

import Mathlib
import Definitions.hex_27.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodEigSumSupComplEigSumEqTop
import Mathlib
import Definitions.hex_31.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_RowsExhaust
import Definitions.hex_20.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverEta
import Definitions.hex_90.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodEigSumSupComplEigSumEqTopStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef NumberField IsDedekindDomain GlobalTheory.EtaJoin
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.goodEigSum_sup_compl_eigSum_eq_top : ∀ (D : D7) (i : D.nd.Loc), ZRat D (D.nd.mu i) (D.nd.j i) → SpecPr D i → D.nd.eigSum i ↑(D.nd.Zgood i) ⊔ D.nd.eigSum i (↑(D.nd.Zgood i))ᶜ = ⊤ := by sorry
