-- Prove2me | Theorems.hex_be.hex_ce.Thm_P2M_UpperTheory_V_Cu2_TenInd_ti_cp_conj__0854c2f4af2b
-- name    : P2M_UpperTheory_V_Cu2_TenInd_ti_cp_conj__0854c2f4af2b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T15:44:40.259103+00:00
-- url     : https://prove2.me/theorems/bece8440-8b89-5897-ad47-567f2b0a2ebb
-- title:
--   P2 M Upper Theory V Cu2 Ten Ind ti cp conj  0854c2f4af2b: P2 M Upper Theory V Cu2 Ten Ind ti cp conj  0854c2f4af2b
-- statement:
--   The P2 M Upper Theory V Cu2 Ten Ind ti cp conj  0854c2f4af2b construction uses the P2 M Upper Theory V Cu2 Ten Ind ti cp conj  0854c2f4af2b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/FiniteOrderCongruences/PTenInd.lean#L56-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/FiniteOrderCongruences/PTenInd.lean#L56-L60

import Definitions.hex_8c.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_FiniteOrderCongruences_TwistIne
import Definitions.hex_f1.hex_2d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_FiniteOrderCongruences_PTenInd
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N IsLocalRing Polynomial
open UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Ws UpperTheory.V.Sd UpperTheory.V.Sd.S3
open UpperTheory.V.Cu
open scoped Matrix
open UpperTheory UpperTheory.V UpperTheory.V.Cu2
open UpperTheory.V.Cu2.TenInd
variable {k : Type} [Field k]

theorem P2M_UpperTheory_V_Cu2_TenInd_ti_cp_conj__0854c2f4af2b {n : ℕ} (c : k) (M : GL (Fin n) k) (N : Matrix (Fin n) (Fin n) k) :
    (c • (((M⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) * N * (M : Matrix (Fin n) (Fin n) k))).charpoly =
      (c • N).charpoly := by sorry

alias «UpperTheory».«V».«Cu2».«TenInd».«ti_cp_conj'» := P2M_UpperTheory_V_Cu2_TenInd_ti_cp_conj__0854c2f4af2b
