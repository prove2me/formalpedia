-- Prove2me | Theorems.hex_a9.hex_40.Thm_UpperTheory_V_X_Kato_finExt
-- name    : UpperTheory.V.X.Kato.finExt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T19:12:06.205228+00:00
-- url     : https://prove2.me/theorems/a940498f-faf7-54b5-82f3-50a52eb424a5
-- title:
--   Kato: fin Ext
-- statement:
--   The Kato construction uses the fin Ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/KatoFinExt.lean#L67-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/KatoFinExt.lean#L67-L78

import Mathlib
import Definitions.hex_ad.hex_d8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_QuotRepMk
import Definitions.hex_fc.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompactGroupRepDefinedOverFiniteExtension
import Definitions.hex_f5.hex_69.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_KatoFinExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published.Kato

theorem UpperTheory.V.X.Kato.finExt :
    ∀ (l : ℕ) [Fact l.Prime] (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] (E : IntermediateField ℚ_[l] (Qbar l)) [FiniteDimensional ℚ_[l] ↥E] (n : ℕ) (r : Γ →* GL (Fin n) ↥E) (c : Γ → Fin n → Qbar l), c ∈ Z1 (Loc.colRep (toBar r)) → ∃ E' : IntermediateField ℚ_[l] (Qbar l), FiniteDimensional ℚ_[l] ↥E' ∧ E ≤ E' ∧ ∀ g i, c g i ∈ E' := by sorry
