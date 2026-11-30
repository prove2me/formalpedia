-- Prove2me | Theorems.hex_bd.hex_22.Thm_UpperTheory_Gal_Mod_spHqBij
-- name    : UpperTheory.Gal.Mod.spHqBij
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:17:40.943607+00:00
-- url     : https://prove2.me/theorems/bd22c0dd-b07f-5e94-8c41-4ac45254cb7c
-- title:
--   Mod: sp Hq Bij
-- statement:
--   The Mod construction uses the sp Hq Bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/BasicOpenSections/PSpHqBij.lean#L20-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/BasicOpenSections/PSpHqBij.lean#L20-L36

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_0b.hex_43.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PSpHqBij
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Mod

theorem UpperTheory.Gal.Mod.spHqBij : ∀ (l : ℕ) [Fact l.Prime] {E E' : Spc} (f : E ⟶ E') (n i : ℤ),
    (∀ k : ℕ, Function.Bijective (pull _ f (tw (l ^ k) i) n)) →
      Function.Bijective (pullHQ l f n i) := by sorry
