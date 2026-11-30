-- Prove2me | Theorems.hex_bd.hex_82.Thm_P2M_UpperTheory_Kun_c__cc_c290b8115e3e
-- name    : P2M_UpperTheory_Kun_c__cc_c290b8115e3e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:44:17.391874+00:00
-- url     : https://prove2.me/theorems/bd82054d-742c-51c9-8525-789fe0b255ff
-- title:
--   P2 M Upper Theory Kun c  cc c290b8115e3e: P2 M Upper Theory Kun c  cc c290b8115e3e
-- statement:
--   The P2 M Upper Theory Kun c  cc c290b8115e3e construction uses the P2 M Upper Theory Kun c  cc c290b8115e3e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/MapZeroS.lean#L68-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/MapZeroS.lean#L68-L76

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

theorem P2M_UpperTheory_Kun_c__cc_c290b8115e3e {I Q : Cx R} {T : Scheme.{0}} {s : ℤ} (a : Sec (I.X s) T) (b : Sec (Q.X (s + -1)) T) : c₁ (cc (I := I) (Q := Q) a b) = a := by sorry

alias «UpperTheory».«Kun».«c₁_cc» := P2M_UpperTheory_Kun_c__cc_c290b8115e3e
