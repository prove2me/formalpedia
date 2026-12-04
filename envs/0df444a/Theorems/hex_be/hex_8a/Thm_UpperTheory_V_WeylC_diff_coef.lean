-- Prove2me | Theorems.hex_be.hex_8a.Thm_UpperTheory_V_WeylC_diff_coef
-- name    : UpperTheory.V.WeylC.diff_coef
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T19:19:04.50748+00:00
-- url     : https://prove2.me/theorems/be8a9986-e313-5dd6-a8a6-623d722b9128
-- title:
--   Weyl C: diff coef
-- statement:
--   The Weyl C construction uses the diff coef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/WeylCharacterRegularity/FacApply.lean#L42-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/WeylCharacterRegularity/FacApply.lean#L42-L52

import Mathlib
import Definitions.hex_36.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylCharacterRegularity_IsRegConj
import Definitions.hex_d2.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylAlgebraQuantumDet_IsTop
import Definitions.hex_6a.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylCharacterRegularity_FacApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh Topology
open UpperTheory UpperTheory.V UpperTheory.V.WeylC
variable {E : Type} [Field E] [NumberField E] {a : ℕ}

theorem UpperTheory.V.WeylC.diff_coef (P : Weyl.Pre a) (i j : Fin P.d) : Differentiable ℂ (P.coef i j) := by sorry
