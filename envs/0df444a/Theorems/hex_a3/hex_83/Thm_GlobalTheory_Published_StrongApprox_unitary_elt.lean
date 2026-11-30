-- Prove2me | Theorems.hex_a3.hex_83.Thm_GlobalTheory_Published_StrongApprox_unitary_elt
-- name    : GlobalTheory.Published.StrongApprox.unitary_elt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:25:23.327286+00:00
-- url     : https://prove2.me/theorems/a3832129-940e-5e2d-a982-3339045f1206
-- title:
--   Strong Approx: unitary elt
-- statement:
--   The Strong Approx construction uses the unitary elt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/NotIsCompactUnivFv.lean#L65-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/NotIsCompactUnivFv.lean#L65-L106

import Mathlib
import Definitions.hex_df.hex_82.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeil
import Definitions.hex_c0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmDataIsCMExtAndGramIsHermND
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.Published
open GlobalTheory.Published.StrongApprox
open Matrix Formalism.UG
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.Published.StrongApprox.unitary_elt (c : R →+* R) {J K : Matrix n n R} (hJ : cT c J = J) (hKJ : K * J = 1) (hJK : J * K = 1)
    {i j : n} (hij : i ≠ j) {a b : R} (hab : a * b = 0) (hca : c a = b) (hcb : c b = a) :
    cT c (elt J K i j a b) * J * elt J K i j a b = J := by sorry
