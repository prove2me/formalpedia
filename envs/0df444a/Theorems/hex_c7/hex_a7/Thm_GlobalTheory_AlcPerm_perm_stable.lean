-- Prove2me | Theorems.hex_c7.hex_a7.Thm_GlobalTheory_AlcPerm_perm_stable
-- name    : GlobalTheory.AlcPerm.perm_stable
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:13:51.203127+00:00
-- url     : https://prove2.me/theorems/c7a79818-24cc-5fe6-8e9e-05753dc62a84
-- title:
--   Alc Perm: perm stable
-- statement:
--   The Alc Perm construction uses the perm stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/GLSchemeSubmoduleStableUnderRowPerm.lean#L21-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/GLSchemeSubmoduleStableUnderRowPerm.lean#L21-L44

import Definitions.hex_88.hex_09.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodTopBot
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_df.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_GLSchemeSubmoduleStableUnderRowPerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BasicNotions GlobalTheory.Alc
open GlobalTheory GlobalTheory.AlcPerm

theorem GlobalTheory.AlcPerm.perm_stable : ∀ (k : Type) [Field k] (N : ℕ) (lam : DomWeight N) (M : Submodule k (MvPolynomial (Fin N × Fin N) k)), GlobalTheory.Published.IsGLSubmodule k N lam M → ∀ σ : Equiv.Perm (Fin N), ∀ f ∈ M, rename (fun v : Fin N × Fin N => (σ v.1, v.2)) f ∈ M := by sorry
