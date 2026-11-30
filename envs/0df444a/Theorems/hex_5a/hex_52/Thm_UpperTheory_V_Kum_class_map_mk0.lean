-- Prove2me | Theorems.hex_5a.hex_52.Thm_UpperTheory_V_Kum_class_map_mk0
-- name    : UpperTheory.V.Kum.class_map_mk0
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:51:25.342659+00:00
-- url     : https://prove2.me/theorems/5a52d7df-529d-4661-a03e-7ad9dca49b83
-- title:
--   Kum: class map mk0
-- statement:
--   The Kum construction uses the class map mk0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/KummerTheory/Mk0IdMapCongr.lean#L51-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/KummerTheory/Mk0IdMapCongr.lean#L51-L52

import Mathlib
import Definitions.hex_2a.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PartsSign
import Definitions.hex_0a.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_ConjStableShaFam
import Definitions.hex_8b.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_Mk0IdMapCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base
open scoped nonZeroDivisors
open UpperTheory UpperTheory.V UpperTheory.V.Kum
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K']

theorem UpperTheory.V.Kum.class_map_mk0 (τ : K ≃+* K') (I : (Ideal (𝓞 K))⁰) : clMap τ (ClassGroup.mk0 I) = ClassGroup.mk0 (idMap τ I) := by sorry
