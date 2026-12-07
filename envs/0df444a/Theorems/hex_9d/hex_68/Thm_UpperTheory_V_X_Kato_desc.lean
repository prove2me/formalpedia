-- Prove2me | Theorems.hex_9d.hex_68.Thm_UpperTheory_V_X_Kato_desc
-- name    : UpperTheory.V.X.Kato.desc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:39:27.830482+00:00
-- url     : https://prove2.me/theorems/9d688d3a-a6d4-5306-959d-1b71de5d2885
-- title:
--   Kato: desc
-- statement:
--   The Kato construction uses the desc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/KatoDesc.lean#L9-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/KatoDesc.lean#L9-L48

import Mathlib
import Definitions.hex_ad.hex_d8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_QuotRepMk
import Definitions.hex_45.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_KatoBkMap
import Definitions.hex_f5.hex_69.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_KatoFinExt
import Definitions.hex_55.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_KatoBasis
import Definitions.hex_88.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_KatoDesc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published.Kato

theorem UpperTheory.V.X.Kato.desc :
    ∀ (l : ℕ) [Fact l.Prime] (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (E : IntermediateField ℚ_[l] (Qbar l)) [FiniteDimensional ℚ_[l] ↥E] (n : ℕ) (r : G F Ω →* GL (Fin n) ↥E), BlochKatoSelmerVanishes l (Loc.colRep r) → BlochKatoSelmerVanishes l (Loc.colRep (toBar r)) := by sorry
