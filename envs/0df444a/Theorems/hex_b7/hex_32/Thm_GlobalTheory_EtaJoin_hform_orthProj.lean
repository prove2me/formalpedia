-- Prove2me | Theorems.hex_b7.hex_32.Thm_GlobalTheory_EtaJoin_hform_orthProj
-- name    : GlobalTheory.EtaJoin.hform_orthProj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:37:14.303707+00:00
-- url     : https://prove2.me/theorems/b7328994-8db2-59aa-93d6-d67f770ec48f
-- title:
--   Eta Join: hform orth Proj
-- statement:
--   The Eta Join construction uses the hform orth Proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConcreteProjectorEqOrthogonalProjection.lean#L21-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConcreteProjectorEqOrthogonalProjection.lean#L21-L27

import Mathlib
import Definitions.hex_31.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_RowsExhaust
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_e6.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConcreteProjectorEqOrthogonalProjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef NumberField IsDedekindDomain GlobalTheory.EtaJoin Formalism.DivisionValues
noncomputable section
open GlobalTheory GlobalTheory.EtaJoin
variable {K : Type} [Field K] [StarRing K] {n d : ℕ}

theorem GlobalTheory.EtaJoin.hform_orthProj (H : Matrix (Fin n) (Fin n) K) (E : Matrix (Fin n) (Fin d) K) (Pr : Matrix (Fin d) (Fin n) K)
    (h : IsOrthProj H E Pr) (u : Fin d → K) (x : Fin n → K) :
    hform H (E.mulVec u) (x - E.mulVec (Pr.mulVec x)) = 0 := by sorry
