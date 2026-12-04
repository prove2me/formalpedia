-- Prove2me | Theorems.hex_a0.hex_0f.Thm_Formalism_L2_DIV_heckeFam_formPts_apply
-- name    : Formalism.L2.DIV.heckeFam_formPts_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T13:24:03.096163+00:00
-- url     : https://prove2.me/theorems/a00fc04e-9972-5ab4-82a0-c66c76a8182b
-- title:
--   DIV: hecke Fam form Pts apply
-- statement:
--   The DIV construction uses the hecke Fam form Pts apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisionHeightBoundColumns.lean#L124-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisionHeightBoundColumns.lean#L124-L132

import Mathlib
import Definitions.hex_f1.hex_f0.Def_Formalism_LocalToGlobal_Divisibility_LiftLatInst
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_3b.hex_b5.Def_Formalism_LocalToGlobal_Columns_RowFormsRat
import Definitions.hex_39.hex_39.Def_Formalism_LocalToGlobal_Columns_WmLemmas
import Definitions.hex_d4.hex_5d.Def_Formalism_LocalToGlobal_Columns_AnisotropicOfPositiveDefinite
import Definitions.hex_e5.hex_52.Def_Formalism_LocalToGlobal_Divisibility_DivisionHeightBoundStatement
import Definitions.hex_9a.hex_5b.Def_Formalism_LocalToGlobal_Divisibility_DivisionHeightBoundColumns
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.DivisionValues Formalism.L2.Indef
variable {X : Col.Fields} {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
  (C : Col.CoefPk X n (Col.DecoSet X.E n ST SG)) (Λ : Col.LevFam X.E X.K n SG)

theorem Formalism.L2.DIV.heckeFam_formPts_apply (S0 : Set (HeightOneSpectrum (𝓞 X.E))) (y : Col.LevOff ST SG S0 × ℕ)
    (φ : (Col.formGSD C Λ).EqFun) :
    ((Col.heckeFam (formPts C Λ) S0 y φ : (Col.formGSD C Λ).EqFun) : Col.DecoSet X.E n ST SG → C.V) =
      Col.nbFun X.K C.V y.1.1.asIdeal y.2 (φ : Col.DecoSet X.E n ST SG → C.V) := by sorry
