-- Prove2me | Theorems.hex_49.hex_ef.Thm_GlobalTheory_UPel_HT_LieProj_X_sub_C_mul_basis
-- name    : GlobalTheory.UPel.HT.LieProj.X_sub_C_mul_basis
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:17:10.70849+00:00
-- url     : https://prove2.me/theorems/49ef6247-2499-5537-8659-2160669aa4ca
-- title:
--   Lie Proj: X sub C mul basis
-- statement:
--   The Lie Proj construction uses the X sub C mul basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieRepresentationSpectralProjectors.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieRepresentationSpectralProjectors.lean#L24-L28

import Mathlib
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Definitions.hex_71.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieRepresentationSpectralProjectors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Polynomial
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.LieProj

theorem GlobalTheory.UPel.HT.LieProj.X_sub_C_mul_basis {s : Finset ℂ} {r : ℂ} (hr : r ∈ s) :
    (X - C r) * Lagrange.basis s id r = C (Lagrange.nodalWeight s id r) * Lagrange.nodal s id := by sorry
