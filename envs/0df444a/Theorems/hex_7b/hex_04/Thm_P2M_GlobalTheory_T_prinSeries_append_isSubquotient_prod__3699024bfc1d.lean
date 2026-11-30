-- Prove2me | Theorems.hex_7b.hex_04.Thm_P2M_GlobalTheory_T_prinSeries_append_isSubquotient_prod__3699024bfc1d
-- name    : P2M_GlobalTheory_T_prinSeries_append_isSubquotient_prod__3699024bfc1d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:28:15.530908+00:00
-- url     : https://prove2.me/theorems/7b047e01-f818-52c0-a5a3-7fc89c4dd557
-- title:
--   P2 M Global Theory T prin Series append is Subquotient prod  3699024bfc1d: P2 M Global Theory T prin Series append is Subquotient prod  3699024bfc1d
-- statement:
--   The P2 M Global Theory T prin Series append is Subquotient prod  3699024bfc1d construction uses the P2 M Global Theory T prin Series append is Subquotient prod  3699024bfc1d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PrincipalSeriesAppendEquivParabolicProductStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PrincipalSeriesAppendEquivParabolicProductStatement.lean#L9-L10

import Mathlib
import Definitions.hex_e1.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrincipalSeriesAppendEquivParabolicProduct
import Definitions.hex_9b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIwVecTrivial
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_ad.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrincipalSeriesAppendEquivParabolicProductStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead GlobalTheory.ThetaGL GlobalTheory.TameIwahori ValuativeRel
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_prinSeries_append_isSubquotient_prod__3699024bfc1d : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (r t : ℕ) (ψ₁ : Fin r → kˣ →* ℂˣ) (ψ₂ : Fin t → kˣ →* ℂˣ) (V : Type) [AddCommGroup V] [Module ℂ V] (W : Type) [AddCommGroup W] [Module ℂ W] (A : Representation ℂ (GL (Fin r) k) V) (B : Representation ℂ (GL (Fin t) k) W), Nonempty (A.Equiv (prinSeries ψ₁)) → Nonempty (B.Equiv (prinSeries ψ₂)) → IsSubquotient (prinSeries (Fin.append ψ₁ ψ₂)) (prod₂ A B) := by sorry

alias «GlobalTheory».«T».«prinSeries_append_isSubquotient_prod₂» := P2M_GlobalTheory_T_prinSeries_append_isSubquotient_prod__3699024bfc1d
