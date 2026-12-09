-- Prove2me | Theorems.hex_b9.hex_bb.Thm_Formalism_L2_Col_dsigC_isFdeg
-- name    : Formalism.L2.Col.dsigC_isFdeg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T04:29:27.158426+00:00
-- url     : https://prove2.me/theorems/b9bbbea4-7e6a-561e-b3ff-8998aa8aca4f
-- title:
--   Col: dsig C is Fdeg
-- statement:
--   The Col construction uses the dsig C is Fdeg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ReferenceActionRationalLevels.lean#L1001-L1012
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ReferenceActionRationalLevels.lean#L1001-L1012

import Mathlib
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_eb.hex_6b.Def_Formalism_LocalToGlobal_Columns_AlgebraMapMemMaximalIdealPowIff
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_36.hex_3b.Def_Formalism_LocalToGlobal_Columns_DiamondPreservesRamified
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
import Definitions.hex_3b.hex_b5.Def_Formalism_LocalToGlobal_Columns_RowFormsRat
import Definitions.hex_ad.hex_77.Def_Formalism_LocalToGlobal_Columns_RowFormsSym
import Definitions.hex_12.hex_d6.Def_Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
import Definitions.hex_c4.hex_1b.Def_Formalism_LocalToGlobal_Columns_SummandSlopeAtDecoratedLattice
import Definitions.hex_d2.hex_3a.Def_Formalism_LocalToGlobal_Columns_BrzoPairAtZeroRight
import Definitions.hex_f9.hex_bc.Def_Formalism_SizeWindowBrackets_Chain2aCoreNoAnalytic
import Definitions.hex_14.hex_05.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_SecondStepGluing
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_62.hex_f4.Def_Formalism_FormalDegreeBessel_StatementDS
import Definitions.hex_60.hex_5f.Def_Formalism_FormalDegreeBessel_FdegFactorial
import Definitions.hex_3b.hex_d3.Def_Formalism_LocalToGlobal_Columns_ReferenceActionRationalLevels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)

theorem Formalism.L2.Col.dsigC_isFdeg (hHC : HCFormalDegreeCD) {P : HCParam R} {τ : X.Tau} (hP : RowPar.of P = W.row τ) (C : Formalism.BasicNotions.CDHaar)
    {p q : ℕ} (e : Fin p ⊕ Fin q ≃ Fin (2 * R.rS + R.k + 1))
    (h1 : ∀ i, Formalism.MainNotions.S.epsSH R (e (Sum.inl i)) = true) (h2 : ∀ j, Formalism.MainNotions.S.epsSH R (e (Sum.inr j)) = false)
    (μ : MeasureTheory.Measure (Formalism.REAL.UJ (Formalism.MainNotions.S.epsSH R)))
    (hμ : ∀ A : Set (Formalism.REAL.UJ (Formalism.MainNotions.S.epsSH R)), MeasurableSet A →
      μ A = C.cd p q {g | ∃ a ∈ A, Formalism.MainNotions.S.umat a = Matrix.reindex e e (Formalism.BasicNotions.UpqT.mat g)})
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : Matrix (Fin (2 * R.rS + R.k + 1)) (Fin (2 * R.rS + R.k + 1)) ℂ → (H →L[ℂ] H)) (w : H)
    (hσ : Formalism.MainNotions.S.IsDS (Formalism.MainNotions.S.epsSH R) (Formalism.MainNotions.S.lamSH R P) σ) (hw : w ≠ 0) :
    Formalism.MainNotions.S.fdegOf μ σ w = dsigC W τ := by sorry
