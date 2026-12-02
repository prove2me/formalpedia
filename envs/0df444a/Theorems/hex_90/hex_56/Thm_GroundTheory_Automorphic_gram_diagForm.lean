-- Prove2me | Theorems.hex_90.hex_56.Thm_GroundTheory_Automorphic_gram_diagForm
-- name    : GroundTheory.Automorphic.gram_diagForm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T12:57:22.116153+00:00
-- url     : https://prove2.me/theorems/905670dd-4ec9-518f-9a04-49fc4f5e2b7d
-- title:
--   Automorphic: gram diag Form
-- statement:
--   The Automorphic construction uses the gram diag Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianLocalForms.lean#L180-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianLocalForms.lean#L180-L195

import Mathlib
import Definitions.hex_ce.hex_b4.Def_GroundTheory_AutomorphicForms_HermitianBinaryValues
import Definitions.hex_30.hex_4a.Def_GroundTheory_AutomorphicForms_UnitaryGroupScheme
import Definitions.hex_bf.hex_10.Def_GroundTheory_AutomorphicForms_HermitianLocalForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Module Matrix TensorProduct
variable {F A : Type*} [Field F] [Field A] [Algebra F A] [Algebra.IsQuadraticExtension F A]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem GroundTheory.Automorphic.gram_diagForm (a : ι → Fˣ) :
    gram (diagForm (E := A) a).toSesq (Pi.basisFun A ι) =
      diagonal fun i => algebraMap F A (a i) := by sorry
