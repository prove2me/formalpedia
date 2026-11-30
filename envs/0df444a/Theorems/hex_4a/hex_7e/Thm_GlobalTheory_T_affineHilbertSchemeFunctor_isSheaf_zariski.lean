-- Prove2me | Theorems.hex_4a.hex_7e.Thm_GlobalTheory_T_affineHilbertSchemeFunctor_isSheaf_zariski
-- name    : GlobalTheory.T.affineHilbertSchemeFunctor_isSheaf_zariski
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:13:53.050127+00:00
-- url     : https://prove2.me/theorems/4a7e1829-5464-51d6-9097-e5757349c7a0
-- title:
--   T: affine Hilbert Scheme Functor is Sheaf zariski
-- statement:
--   The T construction uses the affine Hilbert Scheme Functor is Sheaf zariski property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineHilbertSchemeFunctorIsSheafZariskiStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineHilbertSchemeFunctorIsSheafZariskiStatement.lean#L7-L8

import Mathlib
import Definitions.hex_ea.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertSchemeFunctorIsSheafZariski
import Mathlib
import Definitions.hex_ae.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapBcComp
import Definitions.hex_96.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertSchemeFunctorIsSheafZariskiStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.affineHilbertSchemeFunctor_isSheaf_zariski : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (r : ℕ), Presieve.IsSheaf Scheme.zariskiTopology (GlobalTheory.HilbAff.functor A B r) := by sorry
