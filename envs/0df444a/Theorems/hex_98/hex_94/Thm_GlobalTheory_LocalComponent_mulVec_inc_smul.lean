-- Prove2me | Theorems.hex_98.hex_94.Thm_GlobalTheory_LocalComponent_mulVec_inc_smul
-- name    : GlobalTheory.LocalComponent.mulVec_inc_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:32:59.965143+00:00
-- url     : https://prove2.me/theorems/9894e0f6-7935-5e45-9975-d26394edff1a
-- title:
--   Local Component: mul Vec inc smul
-- statement:
--   The Local Component construction uses the mul Vec inc smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsLocalComponentUnitaryMatrix.lean#L67-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsLocalComponentUnitaryMatrix.lean#L67-L71

import Mathlib
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_20.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfIdem
import Definitions.hex_d3.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIdeleGenerator
import Definitions.hex_2a.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLocalComponentUnitaryMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.InertSign
open scoped BigOperators
open GlobalTheory GlobalTheory.LocalComponent

theorem GlobalTheory.LocalComponent.mulVec_inc_smul (D : D7) {n : ℕ} (H : Matrix (Fin n) (Fin n) (AE D)) (c : ℕ) (x : Fin n → D.host.E)
    (i : Fin n) : H.mulVec (fun j => inc D (((c : D.host.E) • x) j)) i =
      (c : AE D) * H.mulVec (fun j => inc D (x j)) i := by sorry
