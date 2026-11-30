-- Prove2me | Theorems.hex_68.hex_98.Thm_P2M_LateralTheory_EtaleTrace_StepPf_eval__mul_left_39d1a74d7861
-- name    : P2M_LateralTheory_EtaleTrace_StepPf_eval__mul_left_39d1a74d7861
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:30:43.287804+00:00
-- url     : https://prove2.me/theorems/689884ff-ad15-5225-b640-fded3dafcc68
-- title:
--   P2 M Lateral Theory Etale Trace Step Pf eval  mul left 39d1a74d7861: P2 M Lateral Theory Etale Trace Step Pf eval  mul left 39d1a74d7861
-- statement:
--   The P2 M Lateral Theory Etale Trace Step Pf eval  mul left 39d1a74d7861 construction uses the P2 M Lateral Theory Etale Trace Step Pf eval  mul left 39d1a74d7861 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/StepPf.lean#L8-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/StepPf.lean#L8-L17

import Definitions.hex_94.hex_e0.Def_Development_EtaleCohomology_EtaleTrace_LCoverCut
import Definitions.hex_8a.hex_1f.Def_Development_EtaleCohomology_EtaleTrace_StepPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.StepPf

theorem P2M_LateralTheory_EtaleTrace_StepPf_eval__mul_left_39d1a74d7861 {k R σ : Type} [CommSemiring k] [CommSemiring R] (f : k →+* R) (x : σ → R) (r : R)
    {m : ℕ} {F : MvPolynomial σ k} (hF : F.IsHomogeneous m) :
    eval₂ f (fun j => r * x j) F = r ^ m * eval₂ f x F := by sorry

alias «LateralTheory».«EtaleTrace».«StepPf».«eval₂_mul_left» := P2M_LateralTheory_EtaleTrace_StepPf_eval__mul_left_39d1a74d7861
