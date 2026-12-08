-- Prove2me | Theorems.hex_4d.hex_d6.Thm_P2M_Formalism_L2_Col_periodC_eq_ipCl__0ec976ac70c4
-- name    : P2M_Formalism_L2_Col_periodC_eq_ipCl__0ec976ac70c4
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T00:41:47.165634+00:00
-- url     : https://prove2.me/theorems/4dd69ec1-8953-5a04-8c61-c850cbca5197
-- title:
--   P2 M Formalism L2 Col period C eq ip Cl  0ec976ac70c4: P2 M Formalism L2 Col period C eq ip Cl  0ec976ac70c4
-- statement:
--   The P2 M Formalism L2 Col period C eq ip Cl  0ec976ac70c4 construction uses the P2 M Formalism L2 Col period C eq ip Cl  0ec976ac70c4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecordInst.lean#L60-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecordInst.lean#L60-L63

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

theorem P2M_Formalism_L2_Col_periodC_eq_ipCl__0ec976ac70c4 (hX : X.Ok) (σ₀ : X.K →+* ℂ) (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x)) (hM : (rowGSD W ΛM).Ok)
    (w : (ptGSD W ΛM).Cl → (ptEv W ΛM σ₀ hσ).Y → ℂ) (z : Fin ((rowGSD W ΛM).hDim hM) → ℂ) :
    periodC W ΛM hX σ₀ hσ hM w z = (ptEv W ΛM σ₀ hσ).ipCl (ptOk W ΛM hX) (jMCL W ΛM σ₀ hσ hM z) w := by sorry

alias «Formalism».«L2».«Col».«periodC_eq_ipCl'» := P2M_Formalism_L2_Col_periodC_eq_ipCl__0ec976ac70c4
