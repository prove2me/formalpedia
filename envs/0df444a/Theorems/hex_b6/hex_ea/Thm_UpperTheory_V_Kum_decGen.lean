-- Prove2me | Theorems.hex_b6.hex_ea.Thm_UpperTheory_V_Kum_decGen
-- name    : UpperTheory.V.Kum.decGen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:26:33.462875+00:00
-- url     : https://prove2.me/theorems/b6eaf3b4-db28-5dde-b37b-c459d24aa5a3
-- title:
--   Kum: dec Gen
-- statement:
--   The Kum construction uses the dec Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/KummerTheory/DecGen.lean#L176-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/KummerTheory/DecGen.lean#L176-L251

import Definitions.hex_8b.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_Mk0IdMapCongr
import Definitions.hex_44.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_DecGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum

theorem UpperTheory.V.Kum.decGen :
    ∀ (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (A : ValuationSubring Ω) (v : HeightOneSpectrum (𝓞 K)) (σ : G K Ω) (H : Subgroup (G K Ω)),
    IsPlaceOver A v → IsFrob (F := K) A (normV v) σ → IsOpen (H : Set (G K Ω)) → Ine (F := K) A ≤ H → σ ∈ H → Dec (F := K) A ≤ H := by sorry
