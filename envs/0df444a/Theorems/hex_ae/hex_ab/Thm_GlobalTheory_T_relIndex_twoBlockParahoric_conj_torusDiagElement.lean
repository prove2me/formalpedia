-- Prove2me | Theorems.hex_ae.hex_ab.Thm_GlobalTheory_T_relIndex_twoBlockParahoric_conj_torusDiagElement
-- name    : GlobalTheory.T.relIndex_twoBlockParahoric_conj_torusDiagElement
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:48:42.653376+00:00
-- url     : https://prove2.me/theorems/aeab6f34-e6c9-5d7b-91f5-8a02f5856032
-- title:
--   T: rel Index two Block Parahoric conj torus Diag Element
-- statement:
--   The T construction uses the rel Index two Block Parahoric conj torus Diag Element property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RelIndexTwoBlockParahoricConjTorusDiagElementStatement.lean#L6-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RelIndexTwoBlockParahoricConjTorusDiagElementStatement.lean#L6-L12

import Mathlib
import Definitions.hex_35.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexTwoBlockParahoricConjTorusDiagElement
import Definitions.hex_2b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelParam
import Definitions.hex_c9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexTwoBlockParahoricConjTorusDiagElementStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.relIndex_twoBlockParahoric_conj_torusDiagElement : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ϖ : kˣ),
    valuation k (ϖ : k) = uniformizer k →
    ∀ (A D : Type) [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] (e : D → ℤ),
    (((parahoric k A D).map (MulAut.conj (mtor (A := A) ϖ e)).toMonoidHom).relIndex (parahoric k A D) : ℝ) =
      (resCard k : ℝ) ^ ((Fintype.card A : ℤ) * sumAbs e) *
        (((KO k D).map (MulAut.conj (torusElt k D ϖ e)).toMonoidHom).relIndex (KO k D) : ℝ) := by sorry
