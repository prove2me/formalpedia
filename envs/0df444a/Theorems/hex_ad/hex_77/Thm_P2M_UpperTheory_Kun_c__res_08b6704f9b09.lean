-- Prove2me | Theorems.hex_ad.hex_77.Thm_P2M_UpperTheory_Kun_c__res_08b6704f9b09
-- name    : P2M_UpperTheory_Kun_c__res_08b6704f9b09
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:44:17.026718+00:00
-- url     : https://prove2.me/theorems/ad77b521-d1eb-56fd-92b5-dc4cf6819be1
-- title:
--   P2 M Upper Theory Kun c  res 08b6704f9b09: P2 M Upper Theory Kun c  res 08b6704f9b09
-- statement:
--   The P2 M Upper Theory Kun c  res 08b6704f9b09 construction uses the P2 M Upper Theory Kun c  res 08b6704f9b09 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/MapZeroS.lean#L100-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/MapZeroS.lean#L100-L101

import Definitions.hex_3c.hex_db.Def_Development_AutomorphicArithmetic_CupPullbacks_ConstCompSingle
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexBasicPropertiesStatement
import Definitions.hex_e5.hex_0f.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MapZeroS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Pbf
noncomputable section
open UpperTheory UpperTheory.Kun
variable {R : Type} [CommRing R]

theorem P2M_UpperTheory_Kun_c__res_08b6704f9b09 {I Q : Cx R} {V T : Scheme.{0}} {s : ℤ} (g : V ⟶ T) (x : Sec ((LL I Q).X s) T) : c₁ (Sec.res g x) = Sec.res g (c₁ x) := by sorry

alias «UpperTheory».«Kun».«c₁_res» := P2M_UpperTheory_Kun_c__res_08b6704f9b09
