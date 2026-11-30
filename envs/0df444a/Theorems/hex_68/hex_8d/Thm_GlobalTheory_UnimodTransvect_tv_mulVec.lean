-- Prove2me | Theorems.hex_68.hex_8d.Thm_GlobalTheory_UnimodTransvect_tv_mulVec
-- name    : GlobalTheory.UnimodTransvect.tv_mulVec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:29:12.758186+00:00
-- url     : https://prove2.me/theorems/688d651f-ce58-5a6b-981c-9a560ece855f
-- title:
--   Unimod Transvect: tv mul Vec
-- statement:
--   The Unimod Transvect construction uses the tv mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/ExistsGLMovingUnimodularPairToLastBasis.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/ExistsGLMovingUnimodularPairToLastBasis.lean#L25-L28

import Mathlib
import Definitions.hex_48.hex_97.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SubClosed
import Definitions.hex_07.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TensorHomCubes_StabDirectedSystem
import Definitions.hex_06.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ExistsGLMovingUnimodularPairToLastBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx Matrix UpperTheory.V.KL
noncomputable section
open GlobalTheory GlobalTheory.UnimodTransvect
variable {R : Type} [CommRing R] {m : Type} [Fintype m] [DecidableEq m]

theorem GlobalTheory.UnimodTransvect.tv_mulVec (a b : m → R) (h : b ⬝ᵥ a = 0) (v : m → R) :
    ((tv a b h : GL m R) : Matrix m m R) *ᵥ v = v + (b ⬝ᵥ v) • a := by sorry
