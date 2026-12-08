-- Prove2me | Theorems.hex_62.hex_a2.Thm_Formalism_L2_Col_ptEv_gram_unit
-- name    : Formalism.L2.Col.ptEv_gram_unit
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T00:04:54.347672+00:00
-- url     : https://prove2.me/theorems/62a22037-ce50-51e1-af59-be227c78f8bf
-- title:
--   Col: pt Ev gram unit
-- statement:
--   The Col construction uses the pt Ev gram unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecordInst.lean#L48-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecordInst.lean#L48-L58

import Definitions.hex_78.hex_93.Def_Formalism_LocalToGlobal_Columns_Record
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f5.hex_e7.Def_Formalism_LocalToGlobal_Columns_RecLevelDiv
import Definitions.hex_b3.hex_4e.Def_Formalism_LocalToGlobal_Columns_RecordInst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Forms
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) {SG' : Finset (HeightOneSpectrum (𝓞 X.E))}
  (ΛM : LevFam X.E X.K (R.N R.m - 1) SG')
open ComplexOrder

theorem Formalism.L2.Col.ptEv_gram_unit (σ₀ : X.K →+* ℂ) (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x)) :
    IsUnit (ptEv W ΛM σ₀ hσ).gram.det := by sorry
