-- Prove2me | Theorems.hex_91.hex_fc.Thm_GlobalTheory_CompanionTheory_Ar_TsField_exists_span_of_coideal
-- name    : GlobalTheory.CompanionTheory.Ar.TsField.exists_span_of_coideal
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:46:34.738875+00:00
-- url     : https://prove2.me/theorems/91fc9700-0d02-51e3-9541-1bbeb4fea829
-- title:
--   Ts Field: exists span of coideal
-- statement:
--   The Ts Field construction uses the exists span of coideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TorusKernelPrimeQuotient.lean#L57-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TorusKernelPrimeQuotient.lean#L57-L71

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_b5.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharValMultiplicativeStatement
import Definitions.hex_aa.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CompactCentralizerTranslate
import Definitions.hex_82.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsSurjectiveZmodOfNeZero
import Definitions.hex_8d.hex_68.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusKernelPrimeQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TsField
open AddMonoidAlgebra

theorem GlobalTheory.CompanionTheory.Ar.TsField.exists_span_of_coideal (k X : Type) [Field k] [AddCommGroup X] (J : Ideal (AddMonoidAlgebra k X))
    (h1 : ∀ f ∈ J, Coalgebra.counit (R := k) f = 0)
    (h2 : ∀ f ∈ J, TensorProduct.map (J.restrictScalars k).mkQ (J.restrictScalars k).mkQ
      (Coalgebra.comul (R := k) f) = 0) :
    ∃ Y : AddSubgroup X, J = Ideal.span {f | ∃ y ∈ Y, f = AddMonoidAlgebra.single y (1 : k) - 1} := by sorry
