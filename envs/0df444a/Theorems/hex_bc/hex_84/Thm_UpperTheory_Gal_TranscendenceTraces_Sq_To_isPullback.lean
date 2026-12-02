-- Prove2me | Theorems.hex_bc.hex_84.Thm_UpperTheory_Gal_TranscendenceTraces_Sq_To_isPullback
-- name    : UpperTheory.Gal.TranscendenceTraces.Sq.To.isPullback
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T10:24:52.648985+00:00
-- url     : https://prove2.me/theorems/bc849a27-3623-589f-8d4b-61602181e243
-- title:
--   To: is Pullback
-- statement:
--   The To construction uses the is Pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TranscendenceTraces/IsolateSpec.lean#L29-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TranscendenceTraces/IsolateSpec.lean#L29-L30

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_c6.hex_1c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_WtDegConst
import Definitions.hex_0c.hex_8b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_IsolateSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped TensorProduct
open UpperTheory UpperTheory.Gal UpperTheory.Gal.TranscendenceTraces

theorem UpperTheory.Gal.TranscendenceTraces.Sq.To.isPullback {Z S : Scheme.{0}} {p : Z ⟶ S} {A B : Sq p} (t : A.To B) : IsPullback t.k A.r B.r t.g := by sorry
