-- Prove2me | Theorems.hex_6f.hex_c9.Thm_GlobalTheory_TwistRamified_exists_conj_mem
-- name    : GlobalTheory.TwistRamified.exists_conj_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:47:44.43236+00:00
-- url     : https://prove2.me/theorems/6fc9d36a-8c1f-5617-a865-e8a799121fb7
-- title:
--   Twist Ramified: exists conj mem
-- statement:
--   The Twist Ramified construction uses the exists conj mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CuspidalTwistRamifiedCharNeSelf.lean#L74-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CuspidalTwistRamifiedCharNeSelf.lean#L74-L116

import Mathlib
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_ff.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ValuationDivZpowOrd
import Definitions.hex_7c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFixedIff
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_05.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspidalTwistRamifiedCharNeSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.CuspRep Matrix
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.CuspRep Matrix
open GlobalTheory GlobalTheory.TwistRamified
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.TwistRamified.exists_conj_mem {a : ℕ} (ha : 1 ≤ a) (v : HeightOneSpectrum (𝓞 E)) (g : GL (Fin a) (v.adicCompletion E))
    (u : (v.adicCompletion E)ˣ) (hu : IsUnitAt v u) :
    ∃ h ∈ GlobalTheory.LFun.KGL v a, g⁻¹ * h * g ∈ GlobalTheory.LFun.KGL v a ∧ GeneralLinearGroup.det h = u := by sorry
